module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment001
import all RamseyC11.EightEdgeEars.Part02Segment002
import all RamseyC11.EightEdgeEars.Part02Segment003
import all RamseyC11.EightEdgeEars.Part02Segment004
import all RamseyC11.EightEdgeEars.Part02Segment005
import all RamseyC11.EightEdgeEars.Part02Segment006
import all RamseyC11.EightEdgeEars.Part02Segment007
import all RamseyC11.EightEdgeEars.Part02Segment008
import all RamseyC11.EightEdgeEars.Part02Segment009
import all RamseyC11.EightEdgeEars.Part02Segment010
import all RamseyC11.EightEdgeEars.Part02Segment011
import all RamseyC11.EightEdgeEars.Part02Segment012
import all RamseyC11.EightEdgeEars.Part02Segment013
import all RamseyC11.EightEdgeEars.Part02Segment014
import all RamseyC11.EightEdgeEars.Part02Segment015
import all RamseyC11.EightEdgeEars.Part02Segment016


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group33_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w448, some w5817, some w188,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w254, none, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group33_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175585, 31819707425, 36946990113,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group33_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634474551, group33_pathWords0, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group33_pathWords0.checked 17901634474551 = true from checked_of_cells (cells := group33_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w801, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w1673, some w188,
  some w2604, some w1404, none, none, some w17, some w349, some w15, none, some w254, none, some w267, none,
  none, none, none, some w522, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w1555, some w165, none, none, none, none,
  none, some w146, some w1945, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w850, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w9188,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7832
]
private def group33_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32373957921, 36946990113,
  41398195233, 45503370273, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1988731681,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844143908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944295
]⟩

private def group33_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634474647, group33_pathWords1, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group33_pathWords1.checked 17901634474647 = true from checked_of_cells (cells := group33_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, some w267, some w142,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w772, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group33_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2557891361, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group33_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634474775, group33_pathWords2, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group33_pathWords2.checked 17901634474775 = true from checked_of_cells (cells := group33_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, none, some w2211, some w188,
  some w2604, some w1404, none, none, some w17, some w349, some w2592, none, some w254, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, some w871, some w160, some w2084, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, some w850, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6432
]
private def group33_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 0, 32373957665, 36946990113,
  41398195233, 45503370273, 0, 0, 15729124674, 18631729938, 22658261778, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 1988731681,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944039
]⟩

private def group33_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634482711, group33_pathWords3, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group33_pathWords3.checked 17901634482711 = true from checked_of_cells (cells := group33_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w4196, some w107, some w38, some w750, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, none, some w18407, some w2814,
  some w1482, some w283, none, none, some w17, some w349, some w2592, none, some w7335, some w246, some w267, some w2221,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w5595, none, none, none, none,
  none, some w671, some w21, some w871, some w5026, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w3675, some w15492, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w193, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14692, some w14848, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11176
]
private def group33_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 496765391905, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 0, 31047836705, 36947059745,
  40860275745, 43896951841, 0, 0, 15729124674, 18631729938, 22658261778, 0, 31047836994,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40908366135, 45506371895, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2557891617, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2556698935, 2844148279,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883913
]⟩

private def group33_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634609687, group33_pathWords4, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group33_pathWords4.checked 17901634609687 = true from checked_of_cells (cells := group33_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w100, some w1656, none, some w38, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, some w1474,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w302, some w3977, none,
  some w2604, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, some w5839, some w192, none, none, none, none, none, none, none, none,
  some w170, some w1486, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w850, none, some w772, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, some w9145, some w5510, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group33_pathWords5 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 444690813985, 509115323425, 0, 662372242465,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27238441761, 31516631841, 0,
  41398195233, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 40853718390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1988731681,
  0, 2557891361, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357399, 2843944023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group33_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634994967, group33_pathWords5, 2, [0, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group33_pathWords5.checked 17901634994967 = true from checked_of_cells (cells := group33_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, some w2598, none,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, none, none, some w267, none,
  none, none, none, some w522, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w1555, some w326, none, none, none, none,
  none, some w146, some w1945, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w850, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w24850, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7801
]
private def group33_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 31761930801, 0,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41398265124, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1988731681,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2587387172, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357671
]⟩

private def group33_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901638664855, group33_pathWords6, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group33_pathWords6.checked 17901638664855 = true from checked_of_cells (cells := group33_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, none,
  some w2604, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, some w267, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2216, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w1389, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w772, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496, some w7297, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group33_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 0,
  41398195233, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2557891361, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2843882855,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group33_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901638664983, group33_pathWords7, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group33_pathWords7.checked 17901638664983 = true from checked_of_cells (cells := group33_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w1101, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, some w483, some w3978, none,
  some w2604, some w283, none, none, some w17, some w349, some w2592, none, none, none, some w267, none,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, some w850, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12541, none, some w6862, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9146
]
private def group33_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 27181750833, 31745153585, 0,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 22658261778, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 1988731681,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1988301381, 0, 2587391557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357415
]⟩

private def group33_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901638672919, group33_pathWords8, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group33_pathWords8.checked 17901638672919 = true from checked_of_cells (cells := group33_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w2156, some w143, none, some w38, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, some w1474,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w302, some w3977, none,
  some w2604, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, some w2025, some w192, none, none, none, none, none, none, none, none,
  some w13125, some w1486, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w850, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, some w9145, some w5510, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group33_pathWords9 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 443793578545, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27238441761, 31516631841, 0,
  41398195233, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 41390606166, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 41390605911, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1988731681,
  0, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357399, 2843944023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group33_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901639189015, group33_pathWords9, 2, [0, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group33_pathWords9.checked 17901639189015 = true from checked_of_cells (cells := group33_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w11, none, none,
  some w26, some w2, some w136, none, some w131, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2440, some w245, some w2670, none,
  some w79, some w41, none, none, some w1570, some w349, some w2536, some w258, some w2669, none, some w124, some w88,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w1816, some w86, some w2339, some w4814, some w1542, none, none, none, none, none, none,
  some w1420, some w90, some w1873, none, none, none, none, none, none, none, none, some w1645,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, none,
  some w1702, none, some w850, none, none, none, none, none, none, none, some w2065, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204
]
private def group33_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23161578273, 27188110113, 31751512865, 0,
  40926265905, 45507564577, 0, 0, 15729054738, 18631729938, 23161578258, 27188110098, 31751512850,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 36946711653, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 0, 1418306337, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077
]⟩

private def group33_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642867231, group33_pathWords10, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group33_pathWords10.checked 17901642867231 = true from checked_of_cells (cells := group33_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w13, none, none,
  none, some w2, some w136, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2440, some w245, some w2670, none,
  some w80, some w1334, none, none, some w17, some w349, some w2536, some w258, some w2669, none, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, some w871, some w1484, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, none,
  some w2325, none, some w1499, none, none, none, none, none, none, none, some w4307, none,
  some w6054, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group33_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23161578273, 27188110113, 31751512865, 0,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23161578258, 27188110098, 31751512850,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 0, 1450722081, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 0,
  2019902226, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group33_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642867255, group33_pathWords11, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group33_pathWords11.checked 17901642867255 = true from checked_of_cells (cells := group33_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w11, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2440, some w245, some w2670, some w188,
  some w4615, some w1750, none, none, some w17, some w349, some w2536, some w258, some w2669, none, none, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, some w871, some w160, some w2084, none, none, none, none, none, none,
  some w321, some w23, some w882, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, none,
  some w3952, none, some w3955, none, none, none, none, none, none, none, some w6045, none,
  some w8404, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377
]
private def group33_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23161578273, 27188110113, 31751512865, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18631729938, 23161578258, 27188110098, 31751512850,
  0, 0, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 0, 1418158881, 0, 2017813281,
  0, 0, 0, 0, 0, 0, 0, 1418158866, 0,
  2017813266, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661
]⟩

private def group33_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642871319, group33_pathWords12, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group33_pathWords12.checked 17901642871319 = true from checked_of_cells (cells := group33_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w11, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w1101, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2440, some w245, some w2670, none,
  some w79, some w41, none, none, some w17, some w349, some w2536, some w258, some w2669, none, none, none,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, some w1623, none, none, none, none, none, none, none, none, some w376,
  some w9350, some w4379, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, none,
  some w1702, none, some w850, none, none, none, none, none, none, none, some w2065, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group33_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23161578273, 27188110113, 31751512865, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23161578258, 27188110098, 31751512850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390605398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390605415, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 0, 1418306337, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group33_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901647061527, group33_pathWords13, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group33_pathWords13.checked 17901647061527 = true from checked_of_cells (cells := group33_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w1591, some w132, none, none, some w11, none, none,
  none, some w2130, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, none,
  none, none, none, none, none, none, none, some w6, some w13422, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w245, some w2750, none,
  some w79, some w41, none, none, some w17, some w349, some w4143, some w258, some w3158, none, none, none,
  none, none, none, none, none, some w1869, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w5857, none, none, none, none, none, none, none, some w286,
  some w7403, some w29109, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, some w12629, none,
  none, none, none, none, none, none, some w1139, none, some w7808, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group33_pathWords14 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 443799937825, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298341475090, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440855, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 27188110113, 31483077409, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23463568146, 27188110098, 31483077394,
  0, 0, 0, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390605399, 43774150231, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 2587002452, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2586912837, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group33_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901647577623, group33_pathWords14, 3, [3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group33_pathWords14.checked 17901647577623 = true from checked_of_cells (cells := group33_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w1561, some w11, none, none,
  none, some w2, none, none, some w131, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w5359, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w245, some w1344, none,
  some w79, some w41, none, none, some w17, some w349, some w15, some w258, some w708, none, some w11515, some w2026,
  none, none, none, none, none, some w2167, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w2986, some w1009, none, none, none, none,
  none, some w671, some w21, none, some w1057, some w734, none, none, none, none, none, none,
  some w96, some w23, some w5283, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group33_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662265415015, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 41390990658, 43780629826, 0, 0, 0, 0, 0, 27181287843,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391589221, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391588438, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group33_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901644956183, group33_pathWords15, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group33_pathWords15.checked 17901644956183 = true from checked_of_cells (cells := group33_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w132, none, some w38, some w11, none, none,
  some w26, some w2, some w285, none, some w131, none, some w354, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, none, none, none, none, some w1344, none,
  some w2604, some w283, none, none, none, none, none, none, some w708, none, some w10303, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w657, some w1357, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, some w2737, none, some w193, some w4320, none, none, none, none, none, none,
  some w6396, none, some w398, some w17810, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9147, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group33_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508224447250, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 0, 0, 0, 0, 31764027953, 0,
  41398195233, 43896951841, 0, 0, 0, 0, 0, 0, 31764027954,
  0, 41398195218, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 1985250081,
  0, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  1985250066, 0, 2557891602, 2743489554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553365863, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group33_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901651247647, group33_pathWords16, 2, [0, 1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group33_pathWords16.checked 17901651247647 = true from checked_of_cells (cells := group33_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w245, some w4150, some w188,
  some w2604, some w1750, none, none, some w17, some w349, some w15, some w258, some w708, none, some w267, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w1796, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3955, none, some w4544, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8426, some w9186, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group33_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27188110113, 31736824865, 36946990113,
  41398195233, 45504357153, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 41398265154, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813281,
  0, 2554684193, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554467175, 2844009319,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group33_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901651251735, group33_pathWords17, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group33_pathWords17.checked 17901651251735 = true from checked_of_cells (cells := group33_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w1591, some w132, none, some w38, some w11, none, none,
  none, some w2130, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, some w1474,
  none, none, none, none, none, none, none, some w6, some w13422, some w53, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w245, some w2750, none,
  some w2604, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, some w6156, some w192, none, none, none, none, none, none, none, none,
  some w28736, some w1486, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11088, some w2737, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, some w9145, some w5510, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group33_pathWords18 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 443799937825, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298341475090, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440855, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27188110113, 31483077409, 0,
  41398195233, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 41391785814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 41391785559, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733591841, 1985250081,
  0, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357399, 2843944023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group33_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901651771927, group33_pathWords18, 2, [0, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group33_pathWords18.checked 17901651771927 = true from checked_of_cells (cells := group33_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w245, some w1344, none,
  some w2604, some w283, none, none, some w17, some w349, some w15, some w258, some w708, none, some w267, none,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group33_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27188110113, 31764027953, 0,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  0, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group33_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901655441943, group33_pathWords19, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group33_pathWords19.checked 17901655441943 = true from checked_of_cells (cells := group33_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w275, none,
  some w79, some w141, none, none, some w17, some w349, some w15, some w373, some w289, none, none, some w142,
  none, none, none, some w522, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, some w5774, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group33_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 31768290081, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 2019897636, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group33_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901659636631, group33_pathWords20, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group33_pathWords20.checked 17901659636631 = true from checked_of_cells (cells := group33_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, some w275, none,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w289, none, none, none,
  none, none, none, some w522, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, some w584, some w326, none, none, none, none,
  none, some w146, some w1945, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4967, some w515, none, some w12629, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group33_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1754935588, 2023371044, 0, 2587002452, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group33_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901663830679, group33_pathWords21, 3, [3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group33_pathWords21.checked 17901663830679 = true from checked_of_cells (cells := group33_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w440, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3270, some w275, none,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w289, none, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group33_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508292641825, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27256304673, 31768290081, 0,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group33_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901668024887, group33_pathWords22, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group33_pathWords22.checked 17901668024887 = true from checked_of_cells (cells := group33_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, some w275, none,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, some w289, none, some w267, none,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group33_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 31768290081, 0,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2735883657
]⟩

private def group33_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901672219159, group33_pathWords23, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group33_pathWords23.checked 17901672219159 = true from checked_of_cells (cells := group33_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w245, some w275, none,
  some w79, some w41, none, none, some w17, some w349, some w15, some w258, some w289, none, none, none,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, none, some w850, none, none, none, none, none, none, some w2064, none, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group33_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27188110113, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 0,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group33_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901680607767, group33_pathWords24, 3, [0, 1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group33_pathWords24.checked 17901680607767 = true from checked_of_cells (cells := group33_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w600, none, some w453, none, some w50, none, none, none, some w5055,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w6985,
  some w8039, some w3434, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w6993, none, none, some w4208,
  none, none, none, none, none, none, none, some w7001, none, none, none, none,
  none, none, none, none, none, none, some w7009, some w411, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w4576, some w1572, some w2754,
  none, some w1037, none, none, some w436, some w1540, some w15, some w3274, some w1270, some w2753, some w124, some w88,
  none, none, none, some w134, some w2666, some w3976, some w1166, some w2499, some w123, some w176, none, none,
  none, none, some w787, some w82, some w6914, some w8553, some w1116, some w920, none, none, none, none,
  none, some w400, some w86, some w12984, none, some w11578, none, none, none, none, none, none,
  some w18501, some w6931, none, some w15385, none, none, none, none, none, none, none, some w18730,
  some w6945, some w838, none, none, none, none, none, none, none, none, some w18960, some w6960,
  none, none, none, none, none, none, none, none, none, some w19094, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w894, none, some w1641, none, none, none, none, none, none, none, some w1295,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group33_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 296913176995, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690801940,
  517983065620, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983065110, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175121, 32373941569, 36344863281,
  0, 45507564081, 0, 0, 15729124626, 17556871730, 23211909906, 27793174866, 32373937234,
  36344773266, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27792659475,
  31763540387, 36344768931, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761998612, 36946728468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36340738341, 0, 43798525461, 0, 0, 0,
  0, 0, 0, 32373941526, 36946727958, 0, 43777169526, 0, 0,
  0, 0, 0, 0, 0, 36946727271, 41391833447, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391822456, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793868681, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group33_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845071, group33_pathWords25, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group33_pathWords25.checked 17902095845071 = true from checked_of_cells (cells := group33_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w477, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  some w401, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w9502, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w436, some w1540, some w15, some w3658, some w851, some w2753, some w124, some w142,
  none, none, none, some w134, some w2666, some w3152, some w1166, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, some w1109, some w684, some w1276, none, none, none, none,
  none, some w400, some w86, some w9286, none, some w11578, none, none, none, none, none, none,
  some w9268, some w90, none, some w11579, none, none, none, none, none, none, none, some w9301,
  some w113, some w9392, none, none, none, none, none, none, none, none, some w9334, some w29724,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w3514, none, some w1641, none, none, none, none, none, none, none, some w1295,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group33_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726442186360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 15729124626, 17556871730, 23211909906, 27793175826, 32373953554,
  36344773266, 40926265650, 45507564306, 0, 0, 0, 18630611475, 22572140835, 27792643155,
  31763540387, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 36946712148, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36340668981, 0, 43798525461, 0, 0, 0,
  0, 0, 0, 32365564950, 36946711638, 0, 43840084086, 0, 0,
  0, 0, 0, 0, 0, 36812702055, 41391572327, 45402636647, 0,
  0, 0, 0, 0, 0, 0, 0, 39247419000, 45402625656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2309182482, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group33_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845199, group33_pathWords26, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group33_pathWords26.checked 17902095845199 = true from checked_of_cells (cells := group33_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w600, none, some w453, none, some w50, none, none, none, some w5055,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  some w8039, some w3434, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w6993, none, none, some w4208,
  none, none, none, none, none, none, none, some w7001, none, none, none, none,
  none, none, none, none, none, none, some w7009, some w411, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1572, some w2754,
  none, some w1037, none, none, some w950, some w1540, some w15, none, some w1270, none, some w124, some w88,
  none, none, none, some w134, some w2666, some w3976, some w1166, none, some w123, some w176, none, none,
  none, none, some w787, some w82, some w6914, some w8553, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w12984, none, some w4387, none, none, none, none, none, none,
  some w159, some w6931, none, none, none, none, none, none, none, none, none, some w200,
  some w6945, some w838, none, none, none, none, none, none, none, none, some w234, some w6960,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11054, some w829, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, none, some w10081,
  none, none, none, none, none, none, none, none, none, some w7839
]
private def group33_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 296913176995, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983065620, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983065110, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373941569, 36344863281,
  0, 45507564081, 0, 0, 13226113170, 17556871730, 23211909906, 0, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27792659475,
  31763540387, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761998612, 36946728468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36340738341, 0, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946727958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391833447, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1163999890, 1450744370, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 0, 2837648980, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221733
]⟩

private def group33_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845007, group33_pathWords27, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group33_pathWords27.checked 17902095845007 = true from checked_of_cells (cells := group33_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w431, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w213, some w1501, some w14, some w448, some w1644, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, some w1387, some w2977, some w85, some w204,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w10214, some w1554, some w1196, none, none, none, none,
  none, some w146, some w21, some w11407, some w1182, some w2128, none, none, none, none, none, none,
  some w8522, some w23, none, some w13185, none, none, none, none, none, none, none, some w9318,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w9358, some w37,
  none, none, none, none, none, none, none, none, none, some w9386, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group33_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517983196705, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15729124641, 18162939425, 23211909921, 27793175585, 32373949729, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 32373949794,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344863284, 40926257460, 45507551540, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36342178629, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373949734, 36946650198, 0, 43827501174, 0, 0,
  0, 0, 0, 0, 0, 36946858599, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41393923704, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827488649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group33_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095846071, group33_pathWords28, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group33_pathWords28.checked 17902095846071 = true from checked_of_cells (cells := group33_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w3559,
  some w2182, some w3433, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, none, some w3444,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w10103, none, some w291, some w14, some w4777, some w281, some w1421,
  some w79, some w141, none, none, some w436, some w51, some w15, some w3658, some w1413, some w2753, none, some w142,
  none, none, none, some w134, some w2073, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w11386, some w4163, some w162, some w1131, none, none, none, none,
  none, some w400, some w21, some w15172, none, some w2304, none, none, none, none, none, none,
  some w10191, some w3995, none, some w11579, none, none, none, none, none, none, none, some w10239,
  some w4815, some w8599, none, none, none, none, none, none, none, none, some w10295, some w4010,
  none, none, none, none, none, none, none, none, none, some w10331, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476
]
private def group33_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690813220,
  517983000100, 581516372260, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008081, 0, 18630611505, 23211909921, 27792655665, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373937474,
  36344773266, 0, 45507564306, 0, 0, 0, 18630611475, 21783611811, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373952804, 36946662948, 40926261540, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36342178581, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 32373952806, 36946662438, 0, 43840084086, 0, 0,
  0, 0, 0, 0, 0, 36946907751, 41390785127, 43777272199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394710136, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43840071561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876
]⟩

private def group33_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095846231, group33_pathWords29, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group33_pathWords29.checked 17902095846231 = true from checked_of_cells (cells := group33_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w281, some w1421,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, none, none, none, some w142,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1620, some w1996, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w3414, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w1485,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group33_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group33_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095846295, group33_pathWords30, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group33_pathWords30.checked 17902095846295 = true from checked_of_cells (cells := group33_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w59, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w213, some w291, some w14, some w448, some w1644, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, some w1763, some w254, some w2977, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w10214, some w1554, some w165, none, none, none, none,
  none, some w146, some w21, some w1872, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, some w13185, none, none, none, none, none, none, none, some w200,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w234, some w29741,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14481,
  some w4117, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9983, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group33_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517983327265, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15729124641, 18630611505, 23211909921, 27793175585, 32373949729, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 32373957954,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36344863284, 40926257460, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288389, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43827501174, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45404665464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130858785, 1450742321, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742324, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group33_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848119, group33_pathWords31, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group33_pathWords31.checked 17902095848119 = true from checked_of_cells (cells := group33_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, some w422, some w453, none, some w2472, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w11766, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9197, some w691, some w8472, some w14, some w3153, some w3063, some w1421,
  none, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, some w607, some w3410, some w142,
  none, none, none, some w134, some w2882, some w3152, some w2889, some w2499, some w123, some w93, none, none,
  none, none, some w10123, some w82, some w3060, some w2676, some w684, some w546, none, none, none, none,
  none, some w400, some w86, some w11409, some w564, some w2766, none, none, none, none, none, none,
  some w10186, some w90, none, some w11579, none, none, none, none, none, none, none, some w11430,
  some w113, some w11597, none, none, none, none, none, none, none, none, some w11463, some w29714,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11114, some w7791, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24353, none, some w25476, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group33_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 517983327250, 581519358610,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726407657080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147818305, 13581641025, 18579163425, 23211909921, 27792651585, 32365569345, 36344932641,
  0, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 18630611475, 22568077155, 27792643155,
  32365430115, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 22388707860,
  27793175060, 31763108372, 36343288340, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36343288341, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32365430070, 36946711638, 0, 43840084086, 0, 0,
  0, 0, 0, 0, 0, 36810543975, 41391572327, 45400478567, 0,
  0, 0, 0, 0, 0, 0, 0, 39212889720, 45400536696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023372050, 2271433746, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300662631, 0, 2837533543,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group33_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848271, group33_pathWords32, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group33_pathWords32.checked 17902095848271 = true from checked_of_cells (cells := group33_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w59, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, some w2929, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2910, some w3433, none, some w667, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w19923, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w18043, some w291, some w14, none, some w4345, some w188,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w3836, some w2753, some w7943, some w1132,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w6117, some w6933, some w1225, some w165, none, none, none, none,
  none, some w400, some w21, some w11409, some w160, some w2766, none, none, none, none, none, none,
  some w18480, some w23, none, none, none, none, none, none, none, none, none, some w18667,
  some w35, some w19215, none, none, none, none, none, none, none, none, some w18803, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w12568, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group33_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 728120890690, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983326500, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726458775160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 14621942865, 18630611505, 23211909921, 0, 32365631025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373957906,
  36344773266, 40926123330, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 31760558372, 36946989348, 40926253860, 45507555620, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36343288341, 40926122565, 45507555861, 0, 0, 0,
  0, 0, 0, 32365629750, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36813738855, 41390589287, 45403673447, 0,
  0, 0, 0, 0, 0, 0, 0, 39264007800, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271455521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group33_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848023, group33_pathWords33, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 56
  validPaths := (show group33_pathWords33.checked 17902095848023 = true from checked_of_cells (cells := group33_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, some w422, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  some w401, some w15633, none, some w4209, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1540, none, none, some w3836, some w607, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w15109, some w2676, none, some w546, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w662,
  none, some w838, none, none, none, none, none, none, none, none, none, some w2506,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17250, none, none,
  some w14607, some w14666, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w17543, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w14805, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group33_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 581492613460, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 17556871730, 0, 0, 32373957906,
  36946990098, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32365569300, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1159100562, 0, 0,
  2023372306, 2309186834, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2300798228, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2837648743,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group33_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095849039, group33_pathWords34, 2, [1, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group33_pathWords34.checked 17902095849039 = true from checked_of_cells (cells := group33_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w477, some w422, some w453, none, some w2472, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w9502, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9197, some w691, some w8472, some w14, some w3153, some w3063, some w1421,
  none, some w141, none, none, some w11252, some w1540, some w15, none, some w851, some w607, some w3410, some w142,
  none, none, none, some w134, some w2666, some w3152, some w2889, none, some w123, some w93, none, none,
  none, none, some w10123, some w82, some w3060, some w2676, some w684, some w546, none, none, none, none,
  none, some w992, some w86, some w9286, some w564, some w4186, none, none, none, none, none, none,
  some w9268, some w90, none, none, none, none, none, none, none, none, none, some w9301,
  some w113, some w9392, none, none, none, none, none, none, none, none, some w9334, some w1485,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14607, some w7791, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w7293, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group33_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 517983327250, 581519358610,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726442186360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147818305, 13581641025, 18579163425, 23211909921, 27792651585, 32365569345, 36344932641,
  0, 45507564321, 0, 0, 14295660690, 17556871730, 23211909906, 0, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 18630611475, 22572140835, 27792643155,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22388707860,
  27793175060, 31763108372, 36343288340, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36340668981, 40926126405, 45507547701, 0, 0, 0,
  0, 0, 0, 32365564950, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812702055, 41391572327, 45402636647, 0,
  0, 0, 0, 0, 0, 0, 0, 39247419000, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023372306, 2271433746, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2837525863,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group33_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095849231, group33_pathWords35, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group33_pathWords35.checked 17902095849231 = true from checked_of_cells (cells := group33_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, some w148, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8472, some w14, some w4777, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, none, some w142,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1996, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w3414, none, none, none, none, none, none, none, some w1468,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w1711, some w8617,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w23647, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23648, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group33_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 581519448625, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18579163425, 23211909921, 27792655665, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36344932644, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45403682424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1399294241, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1399294244, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group33_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095850263, group33_pathWords36, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group33_pathWords36.checked 17902095850263 = true from checked_of_cells (cells := group33_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w436, some w4563, some w15, some w3658, some w851, some w4796, some w124, some w142,
  none, none, none, some w134, none, some w2746, some w1166, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, some w11431, some w684, some w1276, none, none, none, none,
  none, some w400, some w86, some w958, none, some w5583, none, none, none, none, none, none,
  some w479, some w7901, none, some w11577, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w9393,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14460, none, none, none,
  none, some w3514, none, some w1641, none, none, none, none, none, none, none, some w1295,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25485
]
private def group33_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 15729124626, 18583488274, 23211909906, 27793175826, 32373953554,
  36946929426, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540387, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 36812711700, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0,
  0, 0, 0, 32373940566, 36258292566, 0, 43798524246, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402636664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 893483154, 0, 0, 0,
  0, 2309182482, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837664120
]⟩

private def group33_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876943, group33_pathWords37, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group33_pathWords37.checked 17902095876943 = true from checked_of_cells (cells := group33_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w845, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  some w401, some w311, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, none, none,
  none, some w6518, none, none, some w436, some w5797, some w15, some w5530, some w1312, some w2753, some w124, some w88,
  none, none, none, some w134, some w2666, some w2746, some w1166, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w895, some w1109, some w928, some w4382, none, none, none, none,
  none, some w400, some w86, some w958, none, some w11578, none, none, none, none, none, none,
  some w479, some w90, none, some w11577, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w894, none, some w1641, none, none, none, none, none, none, none, some w1295,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group33_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 591147398740, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43798525521, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 31763544722,
  36344773266, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27180632355,
  31763540387, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373940564, 36946712148, 41391584852, 43798525460, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 0, 43798525461, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43798524246, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group33_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095877711, group33_pathWords38, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group33_pathWords38.checked 17902095877711 = true from checked_of_cells (cells := group33_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w477, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w9502, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w11252, some w4563, some w15, some w4569, some w851, some w4796, some w124, some w142,
  none, none, none, some w134, some w2666, some w2746, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, some w11431, some w684, some w1276, none, none, none, none,
  none, some w992, some w86, some w9286, none, some w4186, none, none, none, none, none, none,
  some w9268, some w7901, none, some w5877, none, none, none, none, none, none, none, some w9301,
  some w113, some w9392, none, none, none, none, none, none, none, none, some w9334, some w9393,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23651, some w312,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11092, none, none, none, some w7302, none, none,
  none, none, none, none, none, none, none, some w25486
]
private def group33_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726442186360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 14295660690, 18583488274, 23211909906, 27173422866, 32373953554,
  36946929426, 40926265650, 45507564306, 0, 0, 0, 18630611475, 22572140835, 27180632355,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 36812711700, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36340668981, 0, 45507547701, 0, 0, 0,
  0, 0, 0, 32365564950, 36258292566, 0, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36812702055, 41391572327, 45402636647, 0,
  0, 0, 0, 0, 0, 0, 0, 39247419000, 45402636664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1403619090, 1737073426,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040181, 0, 0, 0, 2844221749, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837664790
]⟩

private def group33_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095877903, group33_pathWords39, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group33_pathWords39.checked 17902095877903 = true from checked_of_cells (cells := group33_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, some w422, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w15633, none, some w4209, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w9503, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, some w3063, none,
  none, some w6518, none, none, some w436, some w5797, some w15, some w5530, some w3836, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, some w2746, some w2889, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w15109, some w2676, some w18895, some w546, none, none, none, none,
  none, some w400, some w86, some w11409, some w564, some w2766, none, none, none, none, none, none,
  some w479, some w90, none, some w11577, none, none, none, none, none, none, none, some w9302,
  some w113, some w9394, none, none, none, none, none, none, none, none, some w10257, some w29725,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17417, some w14666, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24357, none, some w25489, none, none, none, none, none, none,
  none, none, none, some w10071
]
private def group33_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581492613460, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726443311480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0,
  0, 43798525521, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 32373957906,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27180632355,
  32365430115, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365569300, 36343288340, 40926126420, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36343288341, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43798524246, 0, 0,
  0, 0, 0, 0, 0, 36812772375, 41391572327, 45402706967, 0,
  0, 0, 0, 0, 0, 0, 0, 39248544120, 45402706296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985034898, 2309186834, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300798231, 0, 2837669143,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322104
]⟩

private def group33_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095880783, group33_pathWords40, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group33_pathWords40.checked 17902095880783 = true from checked_of_cells (cells := group33_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, some w422, some w453, none, some w2472, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w9503, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9197, some w691, some w8472, some w14, some w3153, some w3063, some w1421,
  none, some w141, none, none, some w12767, some w4563, some w15, some w4569, some w851, some w607, some w3410, some w142,
  none, none, none, some w134, some w2882, some w2746, some w2889, none, some w123, some w93, none, none,
  none, none, some w10123, some w82, some w3060, some w2676, some w684, some w546, none, none, none, none,
  none, some w992, some w86, some w13010, some w564, some w1274, none, none, none, none, none, none,
  some w10186, some w7901, none, some w30026, none, none, none, none, none, none, none, some w9302,
  some w113, some w9394, none, none, none, none, none, none, none, none, some w10257, some w9393,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23943, some w7791, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24356, none, some w25487, none, none, none, none, none, none,
  none, none, none, some w10071
]
private def group33_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 517983327250, 581519358610,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726443311480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147818305, 13581641025, 18579163425, 23211909921, 27792651585, 32365569345, 36344932641,
  0, 45507564321, 0, 0, 14583691410, 18583488274, 23211909906, 27173422866, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 18630611475, 22568077155, 27180632355,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22388707860,
  27793175060, 31763108372, 36343288340, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812779845, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365430070, 36258292566, 0, 45507233078, 0, 0,
  0, 0, 0, 0, 0, 36812772375, 41391572327, 45402706967, 0,
  0, 0, 0, 0, 0, 0, 0, 39248544120, 45402636664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1900362386, 2271433746, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300793879, 0, 2837664791,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322104
]⟩

private def group33_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095880975, group33_pathWords41, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group33_pathWords41.checked 17902095880975 = true from checked_of_cells (cells := group33_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w845, some w422, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w10421, none, some w13458, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w9503, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1540, none, none, some w1312, some w607, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4153, some w2676, none, some w546, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9302,
  none, some w9394, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6382, none, none,
  some w14607, some w12588, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w17544, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w936, none, none, none, none, none, none,
  none, none, none, some w10071
]
private def group33_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 580132681300, 0, 700776388180, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726443311480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 17556871730, 0, 0, 31763544722,
  36946990098, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32365549140, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812772375, 0, 45402706967, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1098422834, 0, 0,
  2023372306, 2309187346, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2300798740, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322104
]⟩

private def group33_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095881743, group33_pathWords42, 2, [1, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group33_pathWords42.checked 17902095881743 = true from checked_of_cells (cells := group33_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w464, none, none,
  some w26, some w2, some w698, none, some w422, some w453, none, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w135, none, none, none, none, none, some w31, some w2835, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w3063, some w1067,
  none, none, none, none, some w950, some w51, some w15, none, some w1312, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w7353, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3401, some w2676, none, some w546, none, none, none, none,
  none, some w992, some w86, some w3540, some w564, some w1359, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8406, some w4970, none, some w25505, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w936, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group33_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 36946732353,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  32365761555, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373957140, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946977093, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022846789, 2271420741, 0, 2837852485, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group33_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095849999, group33_pathWords43, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group33_pathWords43.checked 17902095849999 = true from checked_of_cells (cells := group33_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w600, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w3434, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w2493, some w1572, some w2754,
  some w1299, some w1037, none, none, some w950, some w51, some w15, none, some w1270, none, some w124, some w88,
  none, none, none, some w134, some w767, some w3976, some w1166, some w5018, some w123, some w176, none, none,
  none, none, some w787, some w82, some w6914, some w407, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w6476, none, some w929, none, none, none, none, none, none,
  some w159, some w90, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w113, some w838, none, none, none, none, none, none, none, none, some w6154, some w114,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12512, none, some w1295,
  none, some w4558, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12650
]
private def group33_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27153439281, 32373941569, 36344863281,
  41391973697, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22567946659, 27792659475,
  31763540387, 36816966675, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761998612, 36946736724, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36282446149, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1698769315, 0, 2271559971, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736018040
]⟩

private def group33_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909519, group33_pathWords44, 3, [2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 51
  validPaths := (show group33_pathWords44.checked 17902095909519 = true from checked_of_cells (cells := group33_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w431, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w1501, some w14, some w448, some w2672, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w1387, some w1199, some w85, some w204,
  none, none, none, some w134, some w319, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w343, some w1196, none, none, none, none,
  none, some w87, some w21, some w11407, some w1182, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w5838,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w7958, some w37,
  none, none, none, none, none, none, none, none, none, some w7978, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, some w250, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24289, none, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25150
]
private def group33_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983196705, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18162939425, 23211909921, 27793175585, 31763704097, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373949794,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390601812, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36342178629, 40926057285, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41393939064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827734409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271386164, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2739233400
]⟩

private def group33_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095911479, group33_pathWords45, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 51
  validPaths := (show group33_pathWords45.checked 17902095911479 = true from checked_of_cells (cells := group33_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w59, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w448, some w2672, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, some w1550, some w254, some w1199, some w85, some w204,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w10204, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w1355,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w1449, some w37,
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
private def group33_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983327265, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27793175585, 31763704097, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373957954,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36282447444, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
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

private def group33_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095913527, group33_pathWords46, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 51
  validPaths := (show group33_pathWords46.checked 17902095913527 = true from checked_of_cells (cells := group33_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w59, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w2330, some w277, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1643, some w10204, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, none, some w17459, some w24457, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w2429, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24458
]
private def group33_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 27181681059,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36282447444, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071457, 0, 2022852145,
  2309186593, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309186599
]⟩

private def group33_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095921687, group33_pathWords47, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group33_pathWords47.checked 17902095921687 = true from checked_of_cells (cells := group33_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w950, none, none, some w4569, none, some w4796, none, some w142,
  none, none, none, none, none, some w2746, none, some w5018, none, some w5590, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7901, none, some w1195, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9393,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14460, none, none, some w312,
  none, some w3514, none, some w2207, none, none, none, none, none, some w12512, none, some w1295,
  none, some w25508, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24364, none, some w25507, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10068
]
private def group33_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13226113170, 0, 0, 27173422866, 0,
  36946929426, 0, 45507564306, 0, 0, 0, 0, 0, 27180632355,
  0, 36816966675, 0, 45406901267, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36258292566, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402636664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 893483154, 0, 0, 1737073426,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  1698769315, 0, 2271559971, 0, 2837910611, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301039446, 0, 2837910358, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740195960
]⟩

private def group33_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095942415, group33_pathWords48, 2, [1, 2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group33_pathWords48.checked 17902095942415 = true from checked_of_cells (cells := group33_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w213, some w2117, some w14, some w448, some w1644, some w1586,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, none, some w246, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group33_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15729124641, 18630289697, 23211909921, 27793175585, 32373949729, 36947060001,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 0,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group33_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095975095, group33_pathWords49, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group33_pathWords49.checked 17902095975095 = true from checked_of_cells (cells := group33_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2117, some w14, some w1972, some w281, some w1586,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w1485,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9967,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group33_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630289697, 23211909921, 27793175841, 32373953569, 36947060001,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161267489, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group33_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095975319, group33_pathWords50, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group33_pathWords50.checked 17902095975319 = true from checked_of_cells (cells := group33_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w477, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w9502, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w11252, some w1540, some w15, some w5804, some w851, none, some w1091, some w142,
  none, none, none, some w134, some w2666, some w3152, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, some w3060, some w27897, some w684, some w1276, none, none, none, none,
  none, some w5253, some w86, some w9286, none, some w4186, none, none, none, none, none, none,
  some w9268, some w90, some w761, some w19315, none, none, none, none, none, none, none, some w9301,
  some w113, some w9392, none, none, none, none, none, none, none, none, some w9334, some w15443,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11092, none, none, none, some w7302, none, none,
  none, none, none, none, none, none, none, some w10099
]
private def group33_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726442186360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 14295660690, 17556871730, 23211909906, 27180365970, 32373953554,
  0, 41397146642, 45507564306, 0, 0, 0, 18630611475, 22572140835, 27792643155,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 31763108372, 36810683220, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36340668981, 0, 45507547701, 0, 0, 0,
  0, 0, 0, 32365564950, 36946711638, 40922911830, 45507367958, 0, 0,
  0, 0, 0, 0, 0, 36812702055, 41391572327, 45402636647, 0,
  0, 0, 0, 0, 0, 0, 0, 39247419000, 45400478584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040181, 0, 0, 0, 2844221749, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209686
]⟩

private def group33_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095976207, group33_pathWords51, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group33_pathWords51.checked 17902095976207 = true from checked_of_cells (cells := group33_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w1501, some w14, some w448, some w2672, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w1387, some w246, some w85, some w204,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w1196, none, none, none, none,
  none, some w87, some w21, some w1447, some w1182, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w29744,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w17297, none, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9980, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group33_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18162939425, 23211909921, 27793175585, 31763704097, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373949794,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926057285, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45405782904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1412925729, 0, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450420516, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group33_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095977015, group33_pathWords52, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group33_pathWords52.checked 17902095977015 = true from checked_of_cells (cells := group33_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w7847, some w14, some w448, some w2672, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, none, some w254, some w246, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w2294, none, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w5868,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14481,
  some w17297, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11070, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group33_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18626349345, 23211909921, 27793175585, 31763704097, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36810487380, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130858785, 1412925729, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446480164, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group33_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095979063, group33_pathWords53, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group33_pathWords53.checked 17902095979063 = true from checked_of_cells (cells := group33_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w7847, some w14, some w2145, some w1673, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1872, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w234, some w5868,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11070, some w472, none, none, none, some w642,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group33_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626349345, 23211909921, 27181811505, 32373957921, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288389, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446480164, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group33_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095979159, group33_pathWords54, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group33_pathWords54.checked 17902095979159 = true from checked_of_cells (cells := group33_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, some w422, some w473, none, some w3452, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w19918, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w18009, some w691, some w7847, some w14, none, some w3063, some w5017,
  none, some w11625, none, none, some w950, some w51, some w15, some w5804, some w1312, some w607, some w4804, some w88,
  none, none, none, some w134, some w2882, some w5531, some w2889, some w3990, some w123, some w93, none, none,
  none, none, some w18189, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w18256, some w86, some w3839, some w564, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w18663,
  some w113, some w19209, none, none, none, none, none, none, none, none, some w18794, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, some w3261, none, some w1738, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group33_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726407668600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147633985, 13581641025, 18626349345, 23211909921, 0, 32365569345, 36812842305,
  0, 45507372353, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 31763544722,
  36946990098, 40923190290, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27180308595,
  32365430115, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23143682580,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 26701537605, 32373940549, 36300202309, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36810544695, 41391572327, 45400479287, 0,
  0, 0, 0, 0, 0, 0, 0, 39212901240, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 2268206166, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group33_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095979023, group33_pathWords55, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group33_pathWords55.checked 17902095979023 = true from checked_of_cells (cells := group33_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7847, some w14, some w2145, some w4345, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w165, none, none, none, none,
  none, some w87, some w21, some w1447, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w140, some w5868,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w12489, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11070, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group33_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626349345, 23211909921, 27181811505, 32365631025, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1446480161, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446480164, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group33_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095981079, group33_pathWords56, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group33_pathWords56.checked 17902095981079 = true from checked_of_cells (cells := group33_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w1680, none, none, none, none, none, none, some w1454, none, none, some w7024,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w2145, some w820, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w18878, some w2993, none, none, none, none,
  none, some w146, some w21, some w10245, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w2759, some w9341, some w1487, none, none, none, none, none, none, none, some w376,
  some w2896, none, none, none, none, none, none, none, none, none, some w509, some w3292,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4306, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9980
]
private def group33_pathWords57 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 728117617990, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181811505, 31763634737, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40922850660, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059749, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 40922850630, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1416071457, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450420516
]⟩

private def group33_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095983255, group33_pathWords57, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group33_pathWords57.checked 17902095983255 = true from checked_of_cells (cells := group33_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, some w1244, none,
  none, some w7514, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w2145, some w820, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w11480, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4306, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9980, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group33_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 0, 728117618245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181811505, 31763634737, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40922850885, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1416071457, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450420516, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group33_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095985175, group33_pathWords58, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group33_pathWords58.checked 17902095985175 = true from checked_of_cells (cells := group33_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w2145, some w2211, some w188,
  some w1483, some w41, none, none, some w17, some w359, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1643, some w2294, none, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w509, some w5868,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12489, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group33_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181811505, 32373957665, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36810487380, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1446480161, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group33_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095987223, group33_pathWords59, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group33_pathWords59.checked 17902095987223 = true from checked_of_cells (cells := group33_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w950, some w4563, some w15, some w4569, some w851, some w4796, some w1091, some w142,
  none, none, none, some w134, none, some w2746, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, some w3060, some w11431, some w684, some w1276, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w7901, some w761, some w5877, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w9393,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w3514, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24354, none, some w8461, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group33_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 13226113170, 18583488274, 23211909906, 27173422866, 32373953554,
  36946929426, 41397146642, 45507564306, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 31763108372, 36812711700, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36258292566, 40922911830, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45402636664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2309182482, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300670806, 0, 2844201814, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group33_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096007951, group33_pathWords60, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group33_pathWords60.checked 17902096007951 = true from checked_of_cells (cells := group33_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w845, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w13364, none, some w3741, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, none, none, some w5017,
  none, some w5589, none, none, some w950, some w1540, some w15, some w5804, some w1312, none, some w1091, some w88,
  none, none, none, some w134, some w2666, some w2746, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, some w15065, some w1109, some w6491, some w4382, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9989, none, none, none, some w4761, none, none,
  none, none, none, none, none, none, none, some w10099
]
private def group33_pathWords61 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 580803237460, 0, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305,
  0, 45402776897, 0, 0, 13226113170, 17556871730, 23211909906, 27180365970, 31763544722,
  0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27180632355,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 31047423572, 36946712148, 40922912340, 43798525460, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040197, 0, 0, 0, 2844209477, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209686
]⟩

private def group33_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096008719, group33_pathWords61, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group33_pathWords61.checked 17902096008719 = true from checked_of_cells (cells := group33_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w9466, none, some w705, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, some w4857, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w2117, some w14, some w2145, some w820, some w4357,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, some w1694, none,
  none, none, none, some w134, some w1741, some w5532, none, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w1239, some w6187, none, none, none, none,
  none, some w87, some w21, some w6139, some w6155, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w7272, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24461, none, some w2874, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group33_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591152621140, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41390925122, 0, 0, 0, 0, 18630611475, 22583675299, 27181811475,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40922850900, 45507225172, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 41390924357, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309191201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309189926, 0, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group33_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096009751, group33_pathWords62, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group33_pathWords62.checked 17902096009751 = true from checked_of_cells (cells := group33_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group33_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w2117, some w14, some w448, some w2672, some w11432,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, none, some w246, some w85, some w204,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w2083, none, none, none, none,
  none, some w87, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, some w250, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17545, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group33_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630289697, 23211909921, 27793175585, 31763704097, 36816966705,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 0,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  2271560481, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2300802644, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group33_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096040503, group33_pathWords63, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group33_pathWords63.checked 17902096040503 = true from checked_of_cells (cells := group33_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch48 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group33_seed0, group33_seed1, group33_seed2, group33_seed3, group33_seed4, group33_seed5, group33_seed6, group33_seed7, group33_seed8, group33_seed9, group33_seed10, group33_seed11, group33_seed12, group33_seed13, group33_seed14, group33_seed15, group33_seed16, group33_seed17, group33_seed18, group33_seed19, group33_seed20, group33_seed21, group33_seed22, group33_seed23, group33_seed24, group33_seed25, group33_seed26, group33_seed27, group33_seed28, group33_seed29, group33_seed30, group33_seed31, group33_seed32, group33_seed33, group33_seed34, group33_seed35, group33_seed36, group33_seed37, group33_seed38, group33_seed39, group33_seed40, group33_seed41, group33_seed42, group33_seed43, group33_seed44, group33_seed45, group33_seed46, group33_seed47, group33_seed48, group33_seed49, group33_seed50, group33_seed51, group33_seed52, group33_seed53, group33_seed54, group33_seed55, group33_seed56, group33_seed57, group33_seed58, group33_seed59, group33_seed60, group33_seed61, group33_seed62, group33_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
