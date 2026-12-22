module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment003


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group7_pathCells0 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, some w5496, some w7297, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group7_pathWords0 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2843882855,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group7_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704018199, group7_pathWords0, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords0.checked 17902704018199 = true from checked_of_cells (cells := group7_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, none, some w319, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, some w266, some w1345, some w326, none, none, none, none,
  none, some w191, some w1974, none, some w282, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  none, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7263, none, none, some w5226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group7_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 36946650708, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 41390606181, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 0, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1988702500, 0, 0, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group7_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704019991, group7_pathWords1, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group7_pathWords1.checked 17902704019991 = true from checked_of_cells (cells := group7_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w1345, some w165, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group7_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group7_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704022039, group7_pathWords2, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords2.checked 17902704022039 = true from checked_of_cells (cells := group7_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  some w1101, some w6592, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w483, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w1974, some w871, some w7389, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9102, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, none, some w7817, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3965
]
private def group7_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181750833, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 36946650213, 39479440965, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416139553, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 0, 2737337925, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570087
]⟩

private def group7_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704026135, group7_pathWords3, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group7_pathWords3.checked 17902704026135 = true from checked_of_cells (cells := group7_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, none, some w1561, some w117, none, none,
  none, some w2, none, none, none, none, some w1396, some w6593, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w7018, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, some w116, none, none, none, none,
  some w79, some w41, none, none, none, some w121, none, none, none, none, some w8566, some w2026,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6143, some w1009, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w7758, none, some w4533,
  none, none, none, none, some w193, some w1918, none, none, none, some w14485, none, none,
  none, none, some w24545, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14675, some w7284,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group7_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 0, 662268372865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 726680429890, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 18630611745, 0, 0, 0, 0,
  40926265905, 45507564577, 0, 0, 0, 18630611730, 0, 0, 0,
  0, 39485662530, 43780629826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650993, 0, 1164481313, 0, 0, 0,
  0, 2557891617, 2844152865, 0, 0, 0, 1164481298, 0, 0,
  0, 0, 2467849538, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2467853908, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group7_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902701920791, group7_pathWords4, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords4.checked 17902701920791 = true from checked_of_cells (cells := group7_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w15, none, some w254, none, some w267, some w1852,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group7_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group7_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902708216343, group7_pathWords5, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group7_pathWords5.checked 17902708216343 = true from checked_of_cells (cells := group7_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w1974, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group7_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group7_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902712406551, group7_pathWords6, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group7_pathWords6.checked 17902712406551 = true from checked_of_cells (cells := group7_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w132, none, none, some w117, none, none,
  some w26, some w2, some w285, none, some w131, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7508, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w14, none, some w1108, none,
  none, some w41, none, none, none, none, some w15, none, some w1157, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10178, none, none, some w1542, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7758, none, none,
  some w1106, none, some w850, none, none, some w1918, none, none, none, none, some w1840, none,
  some w2427, none, none, some w4324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10003, none, none, some w12652, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group7_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508224447250, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 726689666695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 23211909921, 0, 31764026145, 0,
  0, 45507564577, 0, 0, 0, 0, 23211909906, 0, 31764026130,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31819243845, 0, 0, 43789879141, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650993, 0, 0, 1450742561, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 1450742546, 0,
  1988731666, 0, 0, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022908229, 0, 0, 2736031589, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group7_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902716600863, group7_pathWords7, 2, [0, 1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords7.checked 17902716600863 = true from checked_of_cells (cells := group7_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, none, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w80, some w1334, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, none, none, none, none, none,
  none, some w191, some w1974, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w7758, none, none,
  none, none, some w1499, none, none, some w1918, none, none, none, none, none, none,
  some w6054, none, none, some w12735, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group7_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926266145, 45506446113, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650993, 0, 0, 0, 0, 2019902241,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  2019902226, 0, 0, 2844152882, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group7_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902716600887, group7_pathWords8, 3, [0, 1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group7_pathWords8.checked 17902716600887 = true from checked_of_cells (cells := group7_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w188,
  some w4615, some w1750, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3955, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9186
]
private def group7_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813281,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844009319
]⟩

private def group7_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902716604951, group7_pathWords9, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords9.checked 17902716604951 = true from checked_of_cells (cells := group7_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w117, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w1412, some w258, some w1157, none, none, some w456,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, none, none, none, none, none,
  none, some w191, some w1974, some w871, some w3065, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, some w7279, some w3264, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959, some w3965, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11176
]
private def group7_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 36946650213, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 2586911845, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883913
]⟩

private def group7_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902716609047, group7_pathWords10, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group7_pathWords10.checked 17902716609047 = true from checked_of_cells (cells := group7_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells11 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group7_pathWords11 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group7_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902720795159, group7_pathWords11, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords11.checked 17902720795159 = true from checked_of_cells (cells := group7_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w440, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2267, some w8754, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w3270, some w275, none,
  some w80, some w1334, none, none, some w17, some w121, some w15, none, some w289, none, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w406, some w1705, none, none, none, none, none, none, none,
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
private def group7_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508292641825, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 726673938535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27256304673, 31768290081, 0,
  40926266145, 45506446113, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 0, 0, 0, 0, 0,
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

private def group7_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902733378103, group7_pathWords12, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords12.checked 17902733378103 = true from checked_of_cells (cells := group7_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2267, some w8754, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w275, none,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, some w289, none, none, some w142,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w406, some w1705, none, some w162, some w2174, none, none, none, none,
  none, some w191, some w1974, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, some w11101, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, none, none, some w926, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group7_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 726673938535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31768290081, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 1985516321,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 0, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group7_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902733378327, group7_pathWords13, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group7_pathWords13.checked 17902733378327 = true from checked_of_cells (cells := group7_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2267, some w8754, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w275, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w289, none, none, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w406, some w1705, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w1974, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group7_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 726673938535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 41390606181, 45417138021, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group7_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902737572375, group7_pathWords14, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords14.checked 17902737572375 = true from checked_of_cells (cells := group7_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2267, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w275, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, some w289, none, some w267, some w1852,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w406, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w1974, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group7_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31768290081, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group7_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902741766679, group7_pathWords15, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords15.checked 17902741766679 = true from checked_of_cells (cells := group7_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2617, some w11770, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w191, some w1974, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, none, some w4608, some w13218, none, none, none, none, none, none, none, none,
  some w35, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23926, some w3378, none, some w9142, some w6419, none, none,
  none, none, none, none, some w4541, none, some w612, some w926, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group7_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 726673950055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 0, 41390590038, 45417121878, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1754468933, 2022904389, 0, 2468644709, 2737080165, 0, 0,
  0, 0, 0, 0, 2022909014, 0, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group7_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902750155287, group7_pathWords16, 2, [4, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords16.checked 17902750155287 = true from checked_of_cells (cells := group7_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w150, some w116, some w14, some w448, some w1644, some w18621,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1763, none, some w2977, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w10214, some w1554, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, some w13185, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, some w786,
  none, none, none, none, none, some w1119, none, none, none, some w2959, none, none,
  none, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group7_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15442793505, 18630611745, 23211909921, 27793175585, 32373949729, 36344969505,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27793175634, 0,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36344863284, 40926257460, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43827501174, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group7_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169585847, group7_pathWords17, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group7_pathWords17.checked 17903169585847 = true from checked_of_cells (cells := group7_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w600, none, some w453, none, some w579, none, none, none, some w5055,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  some w8039, some w3434, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w6993, none, none, some w4208,
  none, none, none, none, none, none, none, some w7001, none, none, none, none,
  none, none, none, none, none, none, some w7009, some w19933, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1572, some w2754,
  none, some w5863, none, none, some w613, some w121, some w15, some w5811, some w1270, some w4158, some w124, some w88,
  none, none, none, some w134, some w2666, some w3976, some w1166, some w2976, some w123, some w176, none, none,
  none, none, some w656, some w82, some w6914, some w15179, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w12984, none, some w19127, none, none, none, none, none, none,
  some w18482, some w6931, none, none, none, none, none, none, none, none, none, some w18669,
  some w6945, some w19224, none, none, none, none, none, none, none, none, some w18811, some w6960,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w894, none, some w7287, none, none, none, none, none, none, none, some w1295,
  none, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7294
]
private def group7_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 296913176995, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983065620, 581517812500, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983065110, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 726693844600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373941569, 36344863281,
  0, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32373937234,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27792659475,
  31763540387, 36344959635, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 31761998612, 36344861460, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36340738341, 0, 43914846501, 0, 0, 0,
  0, 0, 0, 32366547990, 36946727958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828430695, 41391833447, 45418365287, 0,
  0, 0, 0, 0, 0, 0, 0, 39499077240, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2271559986, 0, 2744677906, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838632056
]⟩

private def group7_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169586831, group7_pathWords18, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group7_pathWords18.checked 17903169586831 = true from checked_of_cells (cells := group7_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w477, none, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w9502, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w4158, some w124, some w142,
  none, none, none, some w134, some w2666, some w3152, some w1166, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w3060, some w11414, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, some w9286, none, some w4186, none, none, none, none, none, none,
  some w9268, some w90, none, none, none, none, none, none, none, none, none, some w9301,
  some w113, some w9392, none, none, none, none, none, none, none, none, some w9334, some w19226,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w3514, none, some w7287, none, none, none, none, none, none, none, some w1295,
  none, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7294
]
private def group7_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726442186360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36344959890, 40926265650, 45507564306, 0, 0, 0, 18630611475, 22572140835, 27792643155,
  31763540387, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31763108372, 36344926740, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36340668981, 0, 45507547701, 0, 0, 0,
  0, 0, 0, 32365564950, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812702055, 41391572327, 45402636647, 0,
  0, 0, 0, 0, 0, 0, 0, 39247419000, 45421434488,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2309182482, 0, 2744677906, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838632056
]⟩

private def group7_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169586959, group7_pathWords19, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group7_pathWords19.checked 17903169586959 = true from checked_of_cells (cells := group7_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, some w422, some w453, none, some w2472, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w11766, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9197, some w691, some w116, some w14, some w3153, some w3063, some w1421,
  none, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w607, some w3410, some w142,
  none, none, none, some w134, some w2882, some w3152, some w2889, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w3060, some w11414, some w684, some w546, none, none, none, none,
  none, some w773, some w86, some w10210, some w564, some w1274, none, none, none, none, none, none,
  some w10186, some w90, none, none, none, none, none, none, none, none, none, some w11430,
  some w113, some w11597, none, none, none, none, none, none, none, none, some w11463, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14599, some w7791, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17537, none, some w7293, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group7_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 517983327250, 581519358610,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726407657080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147818305, 13581641025, 18630611745, 23211909921, 27792651585, 32365569345, 36344932641,
  0, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 18630611475, 22568077155, 27792643155,
  32365430115, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31763108372, 36344926740, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36343193925, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365430070, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36810543975, 41391572327, 45400478567, 0,
  0, 0, 0, 0, 0, 0, 0, 39212889720, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2022921234, 2271433746, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300654951, 0, 2837525863,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group7_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169590031, group7_pathWords20, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group7_pathWords20.checked 17903169590031 = true from checked_of_cells (cells := group7_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w148, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, none, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1643, some w1996, some w162, some w165, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w3414, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w8617,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1051
]
private def group7_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581519448625, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32365426260, 36344932644, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45403682424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222244
]⟩

private def group7_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169590039, group7_pathWords21, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords21.checked 17903169590039 = true from checked_of_cells (cells := group7_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, none, some w165, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group7_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group7_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169591831, group7_pathWords22, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords22.checked 17903169591831 = true from checked_of_cells (cells := group7_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w1680, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, some w7021, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w9196, some w150, some w116, some w1319, none, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w156, some w22, some w352, some w4599, none, some w2218, none, none, none, none,
  none, some w146, some w21, some w871, none, some w10336, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w376,
  some w2896, some w10343, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, some w11240
]
private def group7_pathWords23 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 726673999480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006006065, 15442793505, 18630611745, 22657143585, 0, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36946650468, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650213, 0, 43914847269, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 45417124967, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222501
]⟩

private def group7_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169594007, group7_pathWords23, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group7_pathWords23.checked 17903169594007 = true from checked_of_cells (cells := group7_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, some w1244, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1481, some w266, none, some w474, none, none, none, none,
  none, some w191, some w21, some w2813, none, some w2989, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w5226,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group7_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650693, 0, 43914846789, 0, 0, 0,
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

private def group7_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169595927, group7_pathWords24, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group7_pathWords24.checked 17903169595927 = true from checked_of_cells (cells := group7_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w254, none, none, some w456,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1643, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w25473
]
private def group7_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32365426260, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2837526085
]⟩

private def group7_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169597975, group7_pathWords25, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group7_pathWords25.checked 17903169597975 = true from checked_of_cells (cells := group7_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w4796, some w124, some w142,
  none, none, none, some w134, none, some w2746, some w1166, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w3060, some w11414, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, some w958, none, some w5583, none, none, none, none, none, none,
  some w832, some w7901, none, some w5877, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w9393,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14460, none, none, none,
  none, some w3514, none, some w25523, none, none, none, none, none, none, none, some w1295,
  none, some w25734, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25518
]
private def group7_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36946929426, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540387, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31763108372, 36344926740, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0,
  0, 0, 0, 32366531670, 36258292566, 0, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 45402636664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 893483154, 0, 0, 0,
  0, 2309182482, 0, 2838849298, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844202067, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838839672
]⟩

private def group7_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169618703, group7_pathWords26, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group7_pathWords26.checked 17903169618703 = true from checked_of_cells (cells := group7_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w845, none, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w311, none, some w13458, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, none, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w5249, some w1312, some w4158, some w124, some w88,
  none, none, none, some w134, some w2666, some w2746, some w1166, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w6124, some w1109, some w928, some w4382, none, none, none, none,
  none, some w773, some w86, some w958, none, some w15408, none, none, none, none, none, none,
  some w832, some w90, none, some w11586, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w894, none, some w7287, none, none, none, none, none, none, none, some w1295,
  none, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7294
]
private def group7_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 0, 700776388180, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 0, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544722,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27180632355,
  31763540387, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366532180, 36946712148, 41391584852, 43798525460, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946712421, 0, 43914846533, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914826838, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2271559986, 0, 2744677906, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838632056
]⟩

private def group7_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169619471, group7_pathWords27, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group7_pathWords27.checked 17903169619471 = true from checked_of_cells (cells := group7_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, some w422, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w10421, none, some w3204, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w9503, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, some w3063, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w5249, some w3159, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, some w2746, some w2889, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1643, some w2676, some w4002, some w546, none, none, none, none,
  none, some w773, some w86, some w10210, some w564, some w1274, none, none, none, none, none, none,
  some w832, some w90, none, some w11586, none, none, none, none, none, none, none, some w9302,
  some w113, some w9394, none, none, none, none, none, none, none, none, some w10257, some w19227,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12536, some w7268, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24372, none, some w25527, none, none, none, none, none, none,
  none, none, none, some w10071
]
private def group7_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517983327250, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 580132681300, 0, 728115590740, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726443311480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 32365569345, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27180632355,
  32365430115, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32365426260, 36343288340, 40920823380, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36343193925, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914826838, 0, 0,
  0, 0, 0, 0, 0, 36812772375, 41391572327, 45402706967, 0,
  0, 0, 0, 0, 0, 0, 0, 39248544120, 45422559608,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221522, 2302039058, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302039063, 0, 2838909975,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322104
]⟩

private def group7_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169622543, group7_pathWords28, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group7_pathWords28.checked 17903169622543 = true from checked_of_cells (cells := group7_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w150, some w116, some w14, some w448, some w2672, some w6136,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1550, none, some w1199, some w85, some w204,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w222, some w23, some w1175, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, some w250, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6062, none, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15442793505, 18630611745, 23211909921, 27793175585, 31763704097, 36830537505,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921805910, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301785684, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169651255, group7_pathWords29, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group7_pathWords29.checked 17903169651255 = true from checked_of_cells (cells := group7_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1285, some w343, some w2218, none, none, none, none,
  none, some w146, some w21, some w284, none, some w588, none, none, none, none, none, none,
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
private def group7_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36827199060, 41390601812, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 43774478181, 0, 0, 0,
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

private def group7_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169651351, group7_pathWords30, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords30.checked 17903169651351 = true from checked_of_cells (cells := group7_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1575,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w284, none, some w588, none, none, none, none, none, none,
  some w222, some w23, none, some w1195, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8379,
  none, none, none, some w2067, none, some w11212, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w10083,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8450
]
private def group7_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946929441,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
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
  2838839928
]⟩

private def group7_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169651479, group7_pathWords31, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group7_pathWords31.checked 17903169651479 = true from checked_of_cells (cells := group7_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, some w319, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w343, some w13195, none, none, none, none,
  none, some w191, some w21, some w284, none, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w751, none, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12577, none, some w5226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group7_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 41390601812, 43914831444, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271560241, 0, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301699668, 0, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group7_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169653271, group7_pathWords32, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group7_pathWords32.checked 17903169653271 = true from checked_of_cells (cells := group7_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1643, some w10204, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w1355,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w7269, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9138, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group7_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32365426260, 36282447444, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2302039073, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309187364, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group7_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169655319, group7_pathWords33, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group7_pathWords33.checked 17903169655319 = true from checked_of_cells (cells := group7_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1319, none, none, some w2122,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, none, some w1285, none, some w1526, none, none, none, none,
  none, none, none, some w7370, none, some w10344, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1795,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, some w751, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, some w6062, none, some w3813,
  none, none, none, none, none, none, none, some w631, none, some w8444, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group7_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22657143585, 0, 0, 36344965425,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 0, 36827199060, 0, 45417133652, 0, 0, 0, 0,
  0, 0, 0, 36827199045, 0, 45417133637, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  2271560241, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 2301785684, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2744676933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group7_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169659415, group7_pathWords34, 2, [0, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords34.checked 17903169659415 = true from checked_of_cells (cells := group7_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w473, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w116, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w3991, some w1091, some w142,
  none, none, none, some w134, none, some w3152, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w656, some w82, some w3060, some w11414, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w15443,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w3514, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group7_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630611745, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36833743890, 41397146642, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31763108372, 36344926740, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 45400478584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2309182482, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group7_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169717007, group7_pathWords35, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group7_pathWords35.checked 17903169717007 = true from checked_of_cells (cells := group7_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, none, some w473, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w13364, none, some w3741, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w116, some w14, none, none, some w5017,
  none, some w5589, none, none, some w613, some w121, some w15, some w5804, some w1312, some w3991, some w1091, some w3859,
  none, none, none, some w134, some w2666, some w5531, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w656, some w82, some w6124, some w1109, some w6491, some w4382, none, none, none, none,
  none, some w773, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w14668, none, some w1418, none, none, none, none, none, none, none, some w1295,
  none, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7294
]
private def group7_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 580803237460, 0, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630611745, 23211909921, 0, 0, 36812842305,
  0, 45402776897, 0, 0, 15442793490, 18630611730, 23211909906, 27180365970, 31763544722,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 18630611475, 22572140835, 27180308595,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366532180, 36946712148, 40922912340, 43798525460, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2309191186, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838632056
]⟩

private def group7_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169717775, group7_pathWords36, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group7_pathWords36.checked 17903169717775 = true from checked_of_cells (cells := group7_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2145, some w1313, some w188,
  some w1483, some w1469, none, none, some w17, some w121, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1643, some w2294, none, some w165, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w5868,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6059, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group7_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181811505, 32366810145, 36946990113,
  40923190305, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32365426260, 36810487380, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2268484641, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group7_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169720855, group7_pathWords37, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords37.checked 17903169720855 = true from checked_of_cells (cells := group7_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w2145, some w820, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w1412, none, none, some w246, none, some w456,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w191, some w21, some w13009, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group7_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181811505, 31763634737, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36810487365, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group7_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169724951, group7_pathWords38, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords38.checked 17903169724951 = true from checked_of_cells (cells := group7_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, none, some w473, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w116, some w14, none, none, some w5017,
  none, some w5589, none, none, some w613, some w121, some w15, some w5249, some w1312, some w3991, some w1091, some w3859,
  none, none, none, some w134, none, some w2746, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w773, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group7_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630611745, 23211909921, 0, 0, 36812842305,
  0, 45402776897, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544722,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group7_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169749519, group7_pathWords39, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group7_pathWords39.checked 17903169749519 = true from checked_of_cells (cells := group7_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2145, some w820, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12468,
  none, none, none, some w751, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6062, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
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
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392737, 0, 0, 0,
  2271560241, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301785684, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169782295, group7_pathWords40, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords40.checked 17903169782295 = true from checked_of_cells (cells := group7_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w148, none, some w117, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w127,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w7856, some w1216, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w7855, some w1232, none, none, none, some w456,
  none, none, none, some w134, some w11296, some w1311, none, some w324, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, some w871, some w896, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, some w13169, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group7_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23160460065, 27186991905, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23160460050, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 23160459795, 27186991635,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 41390589797, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774478150, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group7_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169856023, group7_pathWords41, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords41.checked 17903169856023 = true from checked_of_cells (cells := group7_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, none, none, some w456,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w1692, some w896, some w2217, none, none, none, none, none, none,
  some w222, some w23, some w4611, some w1949, none, none, none, none, none, none, none, some w272,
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
private def group7_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650949, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390601302, 43914830934, 0, 0,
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

private def group7_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169913367, group7_pathWords42, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords42.checked 17903169913367 = true from checked_of_cells (cells := group7_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, none, none, some w456,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w2217, none, none, none, none, none, none,
  some w222, some w23, some w5567, some w2082, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w751, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group7_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589782, 43798525014, 0, 0,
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
  2838570104
]⟩

private def group7_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903170372119, group7_pathWords43, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group7_pathWords43.checked 17903170372119 = true from checked_of_cells (cells := group7_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, some w1111, some w453, none, some w579, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w598, some w3329, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, none, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w1618, some w11357, some w4158, some w124, some w88,
  none, none, none, some w134, some w2666, none, some w4780, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w6124, some w1109, some w6143, some w4382, none, none, none, none,
  none, some w773, some w86, none, some w1057, some w15408, none, none, none, none, none, none,
  some w832, some w90, none, some w5291, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17406, some w894, none, some w7287, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w17792, none, none, none, none, none, none,
  none, none, none, some w7294
]
private def group7_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508217039410, 581519358610,
  0, 702637560850, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 0, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180702258, 31763564850,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0,
  31763564835, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366532180, 36946712148, 39495169620, 43798525460, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41391589221, 43914846533, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1981323826, 2271559986, 0, 2744677906, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2737406311,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838632056
]⟩

private def group7_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903171683855, group7_pathWords44, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group7_pathWords44.checked 17903171683855 = true from checked_of_cells (cells := group7_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w15522, none, some w422, some w453, none, some w579, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w13343, none, some w598, some w3329, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, some w3063, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w1618, some w3159, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w4780, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1643, some w2676, some w6143, some w546, none, none, none, none,
  none, some w773, some w86, some w10210, some w564, some w1274, none, none, none, none, none, none,
  some w832, some w90, none, some w5291, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w15444,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14574, some w7268, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17487, none, some w11222, none, none, none, none, none, none,
  none, none, none, some w25528
]
private def group7_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361187654290, 0, 517983327250, 581519358610,
  0, 702637560850, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515708171860, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 32365569345, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180702258, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  31763564835, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32365426260, 36343288340, 39495169620, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36343193925, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 45402706968,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1983551506, 2302039058, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2166989671, 0, 2843812711,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838909976
]⟩

private def group7_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903171686927, group7_pathWords45, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group7_pathWords45.checked 17903171686927 = true from checked_of_cells (cells := group7_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w2555, some w148, some w1561, some w117, none, none,
  none, some w2, none, none, none, none, some w1396, some w6593, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w598, some w19888, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w7492, some w19930,
  none, none, none, none, none, none, none, some w6, none, some w7018, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, some w8566, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w7954, some w19219, none, none, none, none, none, none,
  some w222, some w23, some w18807, some w11585, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24199, some w12627, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991
]
private def group7_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508217764225, 581519448625, 662268372865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 726680429890, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662265427540, 702631016020, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662255903830, 726680413270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 39485662530, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390993989, 45417525829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39485645910, 43914437718, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2167567956, 2586937124, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184
]⟩

private def group7_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903171748375, group7_pathWords46, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group7_pathWords46.checked 17903171748375 = true from checked_of_cells (cells := group7_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w6592, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w483, some w1973, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w134, some w2330, none, some w248, some w324, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w871, some w7389, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, some w7817
]
private def group7_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181750833, 31763630385, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22657143315, 0,
  31763630499, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 39479440965, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737337925
]⟩

private def group7_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903173788183, group7_pathWords47, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group7_pathWords47.checked 17903173788183 = true from checked_of_cells (cells := group7_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, some w845, some w624, some w453, some w527, some w579, none, none, none, some w1369,
  none, some w11662, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, some w311, some w62, some w13465, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, some w13480,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w12771, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w5249, some w5003, some w4158, some w124, some w88,
  none, none, none, some w134, some w14952, some w2746, some w3530, some w2976, some w3998, some w93, none, none,
  none, none, some w656, some w82, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w773, some w86, some w958, some w4177, some w13220, none, none, none, none, none, none,
  some w832, some w90, some w18812, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11140
]
private def group7_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 581519358610,
  662251595650, 702637560850, 0, 0, 0, 298082011555, 0, 434890090915, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 702631999060, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 726697186390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15343248705, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544450,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22573230499, 27180632355,
  31763540115, 36344959635, 39333549075, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946712421, 41392042309, 45418574149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39502419030, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806392
]⟩

private def group7_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903173812751, group7_pathWords48, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords48.checked 17903173812751 = true from checked_of_cells (cells := group7_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w148, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1973, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, none, none, some w456,
  none, none, none, some w134, some w2074, some w1311, some w248, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w2338, some w1922, some w7985, none, none, none, none, none, none,
  some w222, some w23, some w7388, some w3411, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w7819, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group7_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763630385, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 23207250339, 27186991635,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390606149, 45417137989, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479440470, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2744677409, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group7_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903174042135, group7_pathWords49, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords49.checked 17903174042135 = true from checked_of_cells (cells := group7_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w1973, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, some w303, none, none, none, some w456,
  none, none, none, some w134, none, some w1869, some w248, some w324, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2025, some w15448, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, some w9994, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, some w1942, none, none, none, none, none, none,
  none, none, none, some w7795
]
private def group7_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763630385, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27737098659,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390606166, 45417138006, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 1985227057,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 2301699158, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301699159
]⟩

private def group7_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903174304279, group7_pathWords50, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group7_pathWords50.checked 17903174304279 = true from checked_of_cells (cells := group7_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w1111, some w453, some w527, some w579, none, none, none, some w1490,
  none, none, some w15577, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w7494, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w12771, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w1618, some w11357, some w4158, some w124, some w88,
  none, none, none, some w134, some w3058, some w18267, some w4780, some w2976, some w3998, some w93, none, none,
  none, none, some w656, some w82, none, none, some w6143, some w1009, none, none, none, none,
  none, some w773, some w86, none, some w1057, some w7986, none, none, none, none, none, none,
  some w832, some w90, some w7957, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12536, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8422
]
private def group7_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 581519358610,
  662251595650, 702637560850, 0, 0, 0, 298089261475, 0, 0, 508217010595,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272296295, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15343248705, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180702258, 31763564850,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27180673443,
  31763564835, 36344959635, 39333549075, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41391589221, 45418121061, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41392018518, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221522, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2468431207
]⟩

private def group7_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903175877135, group7_pathWords51, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords51.checked 17903175877135 = true from checked_of_cells (cells := group7_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w148, some w1561, some w117, none, none,
  none, some w2, none, none, none, none, some w1396, some w6593, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w7018, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, some w8566, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w6143, some w1009, none, none, none, none,
  none, some w191, some w21, none, some w1057, some w7986, none, none, none, none, none, none,
  some w222, some w23, some w4176, some w11585, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9994, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14614, some w2205, none, none, none, none, none, none, none,
  none, none, some w1991
]
private def group7_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 581519448625, 662268372865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 726680429890, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 39485662530, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41391589221, 45418121061, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390974038, 43914437718, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985227057,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2167555431, 2467448167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184
]⟩

private def group7_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903175877143, group7_pathWords52, 3, [0, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group7_pathWords52.checked 17903175877143 = true from checked_of_cells (cells := group7_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, some w529, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w600, none, some w453, some w354, some w2405, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  none, some w3434, some w2842, some w15752, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11769,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1572, some w2754,
  some w1727, some w19233, none, none, some w613, some w121, some w15, some w5811, some w1270, some w4158, some w2815, some w771,
  none, none, none, some w134, none, some w3976, some w3531, some w2976, some w123, some w176, none, none,
  none, none, some w656, some w82, some w12906, some w15179, some w15268, some w3294, none, none, none, none,
  none, some w146, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w159, some w90, some w11465, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w398, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w14806, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group7_pathWords53 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519358610,
  662372242450, 726796751890, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517812500, 662372241940, 726796751380, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726474504310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373941569, 36344863281,
  41398265121, 45424796961, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32373937234,
  36344959890, 39601984530, 43896951826, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540355, 36344959635, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 31761990420, 36344861460, 39601984020, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 39279736950, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 2843939922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2837791032, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group7_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177974415, group7_pathWords53, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group7_pathWords53.checked 17903177974415 = true from checked_of_cells (cells := group7_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w2334, some w2122,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, none, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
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
private def group7_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763634225, 36344965425,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 0, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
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

private def group7_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177974423, group7_pathWords54, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group7_pathWords54.checked 17903177974423 = true from checked_of_cells (cells := group7_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1421,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1996, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12707
]
private def group7_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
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
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2839049812
]⟩

private def group7_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177974551, group7_pathWords55, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords55.checked 17903177974551 = true from checked_of_cells (cells := group7_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, some w730, none, none, some w453, some w354, some w2405, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w907, none, none, none, none, none, some w31, none, none,
  none, some w11768, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w10106, some w691, some w116, some w14, none, none, none,
  some w2893, some w11601, none, none, some w613, some w121, some w15, none, some w4581, some w4158, some w2815, some w771,
  none, none, none, some w134, some w2666, none, some w3531, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w6124, some w1109, some w1849, some w13216, none, none, none, none,
  none, some w773, some w86, none, some w11464, some w29783, none, none, none, none, none, none,
  some w832, some w90, none, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, some w1840, none,
  none, none, none, some w14810, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485, none, none, none, none, some w25537,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group7_pathWords56 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 581519358610,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726445547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11065058625, 13581641025, 18630611745, 23211909921, 0, 0, 0,
  39250781505, 45424796993, 0, 0, 15442793490, 18630611730, 23211909906, 0, 31763544210,
  36344959890, 39601984530, 43896951826, 0, 0, 0, 18630611475, 22572140835, 0,
  31763540355, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366532180, 36946712148, 39212054100, 45402846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39250780485, 45424795973, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1450742546, 0,
  0, 0, 0, 2839049746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 0, 0, 2839049748, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group7_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177975311, group7_pathWords56, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords56.checked 17903177975311 = true from checked_of_cells (cells := group7_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w2334, some w2122,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1849, some w2220, none, none, none, none,
  none, some w191, some w21, none, some w1577, some w6527, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w10084, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group7_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763634225, 36344965425,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 39212054100, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2839049761, 0, 0, 0, 0, 0, 0,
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

private def group7_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177976343, group7_pathWords57, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group7_pathWords57.checked 17903177976343 = true from checked_of_cells (cells := group7_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells58 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7268, some w5779, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12594, some w2961, none, none, none, none, none, none, none, none,
  none, some w11193
]
private def group7_pathWords58 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2302039058, 2553697298, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806328,
  2837526136, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322025
]⟩

private def group7_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177978383, group7_pathWords58, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group7_pathWords58.checked 17903177978383 = true from checked_of_cells (cells := group7_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w15, none, some w254, none, some w267, some w1852,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1643, none, some w1849, some w165, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3131, some w7269, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7265, none, some w351, none, none, none, none, none, none,
  none, none, none, some w11211
]
private def group7_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32365426260, 0, 39212054100, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2016826401,
  2302039073, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199012711, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837730872
]⟩

private def group7_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177978391, group7_pathWords59, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group7_pathWords59.checked 17903177978391 = true from checked_of_cells (cells := group7_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2145, some w2334, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w2294, some w1849, some w2083, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5214, some w6408, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17604, some w427, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group7_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181811505, 31763634225, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36810487380, 39212054100, 45400421972, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2205570081, 2474005537, 2742440993, 0, 0, 0, 0, 0, 0,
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

private def group7_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903178105367, group7_pathWords60, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group7_pathWords60.checked 17903178105367 = true from checked_of_cells (cells := group7_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, some w38, some w847, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, none, some w6226,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w2334, some w2122,
  some w1298, some w283, none, none, some w17, some w121, some w203, some w1232, none, none, some w267, some w1852,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1849, some w2900, none, none, none, none,
  none, some w191, some w21, some w2338, some w2392, some w7425, none, none, none, none, none, none,
  some w222, some w23, some w7934, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w12706, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group7_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763634225, 36344965425,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40853718885, 45400426309, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39212053590, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2839049249, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group7_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903178236439, group7_pathWords61, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group7_pathWords61.checked 17903178236439 = true from checked_of_cells (cells := group7_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w2334, some w2122,
  some w1298, some w283, none, none, some w17, some w121, some w15, some w303, none, none, some w267, some w1852,
  none, none, none, some w134, none, none, none, some w324, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w1849, some w2900, none, none, none, none,
  none, some w191, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w222, some w23, some w5839, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7799, some w2018, none, none, none, none, none, none, none, none,
  none, some w14779
]
private def group7_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763634225, 36344965425,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40853718390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448184,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743555113
]⟩

private def group7_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903178498583, group7_pathWords62, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group7_pathWords62.checked 17903178498583 = true from checked_of_cells (cells := group7_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w15578, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, some w1396, some w6593, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w15695, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w18271, some w2334, some w2122,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w8566, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w6143, some w1009, none, none, none, none,
  none, some w191, some w21, none, some w1057, some w7986, none, none, none, none, none, none,
  some w222, some w23, some w18980, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9994, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7265, some w2205, none, none, none, none, none, none, none,
  none, none, some w1991
]
private def group7_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218155905, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 726680429890, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662365685095, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181818753, 31763634225, 36344965425,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 39485662530, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41391589221, 45418121061, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41397855318, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985227057,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199012711, 2467448167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184
]⟩

private def group7_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903180071447, group7_pathWords63, 3, [0, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group7_pathWords63.checked 17903180071447 = true from checked_of_cells (cells := group7_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch55 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group7_seed0, group7_seed1, group7_seed2, group7_seed3, group7_seed4, group7_seed5, group7_seed6, group7_seed7, group7_seed8, group7_seed9, group7_seed10, group7_seed11, group7_seed12, group7_seed13, group7_seed14, group7_seed15, group7_seed16, group7_seed17, group7_seed18, group7_seed19, group7_seed20, group7_seed21, group7_seed22, group7_seed23, group7_seed24, group7_seed25, group7_seed26, group7_seed27, group7_seed28, group7_seed29, group7_seed30, group7_seed31, group7_seed32, group7_seed33, group7_seed34, group7_seed35, group7_seed36, group7_seed37, group7_seed38, group7_seed39, group7_seed40, group7_seed41, group7_seed42, group7_seed43, group7_seed44, group7_seed45, group7_seed46, group7_seed47, group7_seed48, group7_seed49, group7_seed50, group7_seed51, group7_seed52, group7_seed53, group7_seed54, group7_seed55, group7_seed56, group7_seed57, group7_seed58, group7_seed59, group7_seed60, group7_seed61, group7_seed62, group7_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group8_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w11650, none, some w132, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, none, some w131, some w453, none, some w12, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w116, some w14, some w245, some w1108, some w18621,
  some w80, some w449, none, none, some w613, some w121, some w15, some w258, some w1157, some w4158, some w85, some w88,
  none, none, none, some w134, some w6898, some w5535, some w1742, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w474, none, none, none, none,
  none, some w773, some w86, none, some w6936, some w1542, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w3412, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24027, some w250, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group8_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371384887585, 0, 508224447265, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508224447250, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611745, 23211909921, 27188110113, 31764026145, 36344969505,
  40926266145, 45507564593, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  36344959890, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 27787340195,
  31764025875, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39494911845, 43789879141, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985231137,
  2271560481, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group8_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903186362927, group8_pathWords0, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group8_pathWords0.checked 17903186362927 = true from checked_of_cells (cells := group8_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3180, some w11666, some w132, some w148, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w1513, some w10474,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w1494, some w7507, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w7840, some w150, some w116, some w14, some w245, some w1108, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, some w134, some w4990, some w15007, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w2080, some w11598, none, none, none, none, none, none,
  some w222, some w23, some w15259, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w7387, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w8444, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group8_pathWords1 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371384818225, 435007167025, 508224447265, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 726674146390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726674138440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186225, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 23211551139, 27187947939,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390602309, 45417134149, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479379030, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479371080, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2744676933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group8_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903186428439, group8_pathWords1, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group8_pathWords1.checked 17903186428439 = true from checked_of_cells (cells := group8_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w19468, some w132, some w31271, none, some w1516, none, none,
  some w26, some w2, some w6190, none, some w131, some w473, none, some w1515, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w31261,
  some w650, some w13489, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w19917, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, none, some w27572, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3839, none, some w739, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w19212,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  none, some w24214, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w4761, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group8_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435007236385, 508224447265, 568386103585, 0,
  728069731105, 0, 0, 251665994770, 298089816850, 371307676690, 0, 508224447250, 591152960530,
  0, 728069731090, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 567247779685, 662265169765, 728065259365, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726406751560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 0,
  35524131474, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402776904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  0, 2220258066, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2844209477, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group8_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112752143, group8_pathWords2, 2, [1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords2.checked 17902112752143 = true from checked_of_cells (cells := group8_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w148, none, some w117, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  some w196, some w11760, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6448, some w1216, some w1108, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w6447, some w1232, some w1157, none, none, some w456,
  none, none, none, some w134, some w11298, some w1311, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w2217, none, none, none, none, none, none,
  some w222, some w23, some w882, some w2082, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14674, some w9160, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group8_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 700391638885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23207645985, 27186991905, 31764026145, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23207645970, 27186991890, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 23207645715, 27186991635,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2467448677, 2737407813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group8_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903186625047, group8_pathWords3, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords3.checked 17903186625047 = true from checked_of_cells (cells := group8_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w1591, some w132, none, none, some w464, none, none,
  some w26, some w2, some w4399, some w1590, some w131, some w453, none, some w50, none, none, none, none,
  some w2687, some w30597, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, some w906, some w7493, some w32781,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w258, none, some w6928, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w3412, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5867,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group8_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 443799937825, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 443799937810, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 435809233315, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265169750, 726438020950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27188110098, 0,
  36326947474, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group8_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902113145359, group8_pathWords4, 2, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords4.checked 17902113145359 = true from checked_of_cells (cells := group8_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, some w132, none, some w443, some w3011, none, none,
  some w26, some w2, some w4399, none, some w131, some w453, some w527, some w579, none, none, none, none,
  some w2687, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w12771, some w116, some w14, some w245, some w1108, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w258, some w1157, some w4158, some w124, some w88,
  none, none, none, some w134, some w14977, some w5535, some w1742, some w2976, some w3998, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1345, some w326, none, none, none, none,
  none, some w773, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w832, some w90, some w1623, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11140
]
private def group8_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610,
  662251595650, 702637560850, 0, 0, 0, 0, 371384723875, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15343248705, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211545235, 27787340195,
  31764025875, 36344959635, 39333549075, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41390605398, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806392
]⟩

private def group8_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903190557199, group8_pathWords5, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group8_pathWords5.checked 17903190557199 = true from checked_of_cells (cells := group8_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w5918, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w1623, some w7984, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, some w17885
]
private def group8_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 726674195815, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390605398, 45417137238, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2838571077
]⟩

private def group8_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903190557207, group8_pathWords6, 3, [3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords6.checked 17903190557207 = true from checked_of_cells (cells := group8_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, some w132, none, none, some w2098, none, none,
  some w26, some w2, some w4399, none, some w131, some w453, some w354, some w2405, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w10106, some w691, some w116, some w14, some w245, some w1108, none,
  some w2893, some w11601, none, none, some w613, some w121, some w15, some w258, some w1157, some w4158, some w2815, some w771,
  none, none, none, some w134, some w14977, some w5535, some w1742, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1849, some w2900, none, none, none, none,
  none, some w773, some w86, none, some w6936, some w1851, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17602
]
private def group8_pathWords7 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610,
  662372242450, 726796751890, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11065058625, 13581641025, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  39250781505, 45424796993, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  36344959890, 39601984530, 43896951826, 0, 0, 0, 18630611475, 23211545235, 27787340195,
  31764025875, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39494911845, 45400426341, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2450753381
]⟩

private def group8_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903194751503, group8_pathWords7, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords7.checked 17903194751503 = true from checked_of_cells (cells := group8_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, some w38, some w847, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w2122,
  some w1298, some w283, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w267, some w1852,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1849, some w2900, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w1851, none, none, none, none, none, none,
  some w222, some w23, some w882, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17602
]
private def group8_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36344965425,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 45400426341, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2450753381
]⟩

private def group8_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903194751511, group8_pathWords8, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords8.checked 17903194751511 = true from checked_of_cells (cells := group8_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w12872, some w275, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w289, none, none, some w456,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w406, some w1705, none, none, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w8618, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group8_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788585265, 31768290081, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45417126006, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group8_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903203140247, group8_pathWords9, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group8_pathWords9.checked 17903203140247 = true from checked_of_cells (cells := group8_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1855, some w1543, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w12872, some w275, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w289, none, none, some w456,
  none, none, none, some w134, some w319, some w2596, some w3659, some w324, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, some w266, some w7935, some w474, none, none, none, none,
  none, some w191, some w21, none, some w4610, some w2989, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w13194, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14781
]
private def group8_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444617366065, 507415927345, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788585265, 31768290081, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22588918179, 27788585379,
  31713495459, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36946650708, 39479310420, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390598021, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 43914707559, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2744669732
]⟩

private def group8_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903203142167, group8_pathWords10, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords10.checked 17903203142167 = true from checked_of_cells (cells := group8_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, some w59, some w148, some w695, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2806, some w275, some w188,
  some w10259, some w41, none, none, some w17, some w121, some w15, none, some w289, none, some w3680, some w456,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w11462, some w2550, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w10181, some w23, some w2894, some w2303, none, none, none, none, none, none, none, some w10201,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w9387, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7269, some w2017, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group8_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 517983327265, 581519448625, 662338819105,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 26752865313, 31768290081, 36946990113,
  39568561185, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41396176194, 43914847554, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 39211923540, 45505458468, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32300505654, 36946650198, 39479171190, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 35771753319, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863528489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2302039073, 2587251745, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2838570072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group8_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903203144215, group8_pathWords11, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group8_pathWords11.checked 17903203144215 = true from checked_of_cells (cells := group8_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w12872, some w275, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w289, none, none, some w456,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w2682, none, none,
  none, none, some w156, some w406, some w1705, some w1285, some w343, some w19126, none, none, none, none,
  none, some w191, some w21, some w284, none, some w588, none, none, none, none, none, none,
  some w222, some w23, some w6498, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w2897, some w13219,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, some w751, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6062, none, some w12732,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5508
]
private def group8_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788585265, 31768290081, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45505475091, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36827199060, 41390601812, 43914716964, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390602326, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 45417133656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  2271560241, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301785684, 0, 2844092196, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570072
]⟩

private def group8_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903203205655, group8_pathWords12, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group8_pathWords12.checked 17903203205655 = true from checked_of_cells (cells := group8_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells13 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group8_pathWords13 : PathTable 10 := ⟨#[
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

private def group8_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903203664407, group8_pathWords13, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group8_pathWords13.checked 17903203664407 = true from checked_of_cells (cells := group8_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w12872, some w275, some w2122,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, some w289, none, some w267, some w1852,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w1849, some w2900, none, none, none, none,
  none, some w191, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w6424, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group8_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788585265, 31768290081, 36344965425,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2838570072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group8_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903211528727, group8_pathWords14, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group8_pathWords14.checked 17903211528727 = true from checked_of_cells (cells := group8_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w10183, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w2218, none, none, none, none,
  none, some w146, some w1945, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  none, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7263, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8449
]
private def group8_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32318433585, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 0, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1988702500, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570343
]⟩

private def group8_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903236694679, group8_pathWords15, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords15.checked 17903236694679 = true from checked_of_cells (cells := group8_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w8511, some w1421,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, some w1996, some w162, some w2174, none, none, none, none,
  none, some w191, some w1974, none, none, some w588, none, none, none, none, none, none,
  some w222, some w23, none, some w3414, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7293
]
private def group8_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31819256865, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 36344932644, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837525863
]⟩

private def group8_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903236694807, group8_pathWords16, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords16.checked 17903236694807 = true from checked_of_cells (cells := group8_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w191, some w1974, some w1872, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w7269, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group8_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 36343288389, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2302039073, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group8_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903236698647, group8_pathWords17, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group8_pathWords17.checked 17903236698647 = true from checked_of_cells (cells := group8_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2612, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w10183, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w134, some w2330, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w191, some w1974, some w871, none, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w751, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10017, none, some w3965, none, none, none, none, none, none,
  none, none, none, some w25511
]
private def group8_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517094939185, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32318433585, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22657143315, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 36946650213, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2271560241, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301699175, 0, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570088
]⟩

private def group8_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903236702743, group8_pathWords18, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords18.checked 17903236702743 = true from checked_of_cells (cells := group8_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w10183, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w1974, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w751, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group8_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32318433585, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2271560241, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group8_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903240888855, group8_pathWords19, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords19.checked 17903240888855 = true from checked_of_cells (cells := group8_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2334, some w2122,
  some w1298, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w751, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7265, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w12678
]
private def group8_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 31763634225, 36344965425,
  39601984545, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2271560241, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199012711, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743489577
]⟩

private def group8_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903245083159, group8_pathWords20, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group8_pathWords20.checked 17903245083159 = true from checked_of_cells (cells := group8_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w59, some w70, none, some w542, none, none,
  some w26, some w2, some w285, some w477, some w422, some w69, none, some w2472, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1665, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w1597, some w3154, some w1444, some w188,
  some w1448, some w141, none, none, some w14881, some w2879, some w1616, some w3271, some w1465, some w607, some w3410, some w142,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w546, none, none, none, none,
  none, some w3394, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w3835, some w90, none, some w1770, none, none, none, none, none, none, none, some w3667,
  some w113, some w3415, none, none, none, none, none, none, none, none, some w4169, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6870
]
private def group8_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 517983327265, 581519909665, 0,
  728120906785, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517983327250, 581519909650,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 22708445985, 27792790305, 32367797025, 36946990113,
  40926139425, 45507564321, 0, 0, 14335644690, 19737760530, 22708445970, 27792790290, 32367797010,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792777525, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32367579990, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41391572327, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741471557
]⟩

private def group8_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706460959, group8_pathWords21, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords21.checked 17903706460959 = true from checked_of_cells (cells := group8_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w70, none, some w11, none, none,
  some w26, some w2, some w136, none, some w422, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w1597, some w1249, some w1444, some w3536,
  some w79, some w41, none, none, some w1478, some w359, some w1616, some w1035, some w1465, some w3535, some w124, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2339, some w564, some w1274, none, none, none, none, none, none,
  some w1420, some w90, none, some w1770, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w1999,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8384, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6870
]
private def group8_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517983327250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22708445985, 27793175105, 32367797025, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124370, 18916942610, 22708445970, 27793174850, 32367797010,
  36344275730, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1447666450, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741471557
]⟩

private def group8_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706468895, group8_pathWords22, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group8_pathWords22.checked 17903706468895 = true from checked_of_cells (cells := group8_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w70, none, some w13, none, none,
  none, some w2, some w136, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w1156, some w448, some w1444, some w3536,
  some w80, some w1275, none, none, some w17, some w359, some w1174, none, some w1465, some w3535, some w85, some w1349,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w1999,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, none, none, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group8_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211885345, 27793175585, 32367797025, 36344275745,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211885330, 0, 32367797010,
  36344275730, 40926266130, 45507560210, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 0, 0,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group8_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706468919, group8_pathWords23, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group8_pathWords23.checked 17903706468919 = true from checked_of_cells (cells := group8_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, some w931,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w1597, none, some w1444, some w3536,
  some w79, some w41, none, none, some w17, some w359, some w1616, none, some w1465, some w3535, none, none,
  none, none, none, none, some w280, none, some w3279, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, none, some w165, none, none, none, none,
  none, some w87, some w21, some w2813, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w10328, none, none, none, none, none, none, none, none, some w509, some w1999,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, none, some w12550, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6426
]
private def group8_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 581466040645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22708445985, 0, 32367797025, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 22708445970, 0, 32367797010,
  36344275730, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32367796755, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43795171719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 0, 2022990625,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839679847
]⟩

private def group8_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706470935, group8_pathWords24, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group8_pathWords24.checked 17903706470935 = true from checked_of_cells (cells := group8_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w70, none, some w2776, none, none,
  some w26, some w2, some w285, some w477, none, some w69, none, some w7017, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1665, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w320, some w1765,
  some w418, some w141, none, none, some w14881, some w2879, some w15, some w3271, some w328, some w1743, some w1091, some w142,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w1276, none, none, none, none,
  none, some w3394, some w86, some w2391, none, some w739, none, none, none, none, none, none,
  some w3835, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w3667,
  some w113, some w3415, none, none, none, none, none, none, none, none, some w4169, some w11603,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3376,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8451
]
private def group8_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 581519909650,
  0, 701530412050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 31764095777, 36848431905,
  41397146657, 45507564321, 0, 0, 14335644690, 19737760530, 23211909906, 27792790290, 31764095762,
  36848431890, 41397146642, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792777525, 32373940549, 36844943205, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32367579990, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41391572327, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45433968248,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2839679830
]⟩

private def group8_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706587935, group8_pathWords25, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group8_pathWords25.checked 17903706587935 = true from checked_of_cells (cells := group8_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w70, none, some w1046, none, none,
  some w26, some w2, some w285, none, some w422, some w69, none, some w3452, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, some w1790, some w1444, some w1765,
  some w1483, some w1772, none, none, some w17, some w51, some w1616, some w1762, some w1465, some w1743, some w4804, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2391, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7774, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4761
]
private def group8_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 581519909665, 0,
  728117957665, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 581519909650,
  0, 728117957650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 27189080865, 32367797025, 36848431905,
  40923190305, 45438366497, 0, 0, 15729124674, 18630613554, 22708445970, 27189080850, 32367797010,
  36848431890, 40923190290, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36844943205, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1419277074, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209477
]⟩

private def group8_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706591775, group8_pathWords26, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group8_pathWords26.checked 17903706591775 = true from checked_of_cells (cells := group8_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w70, none, some w1046, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w1597, some w1790, some w1444, some w1765,
  some w1483, some w1772, none, none, some w17, some w359, some w1616, some w1762, some w1465, some w1743, none, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w1999,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, none, none, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group8_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519909665, 0,
  728117957665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22708445985, 27189080865, 32367797025, 36848431905,
  40923190305, 45438366497, 0, 0, 15729124674, 18916942610, 22708445970, 27189080850, 32367797010,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 0, 0,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group8_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706599959, group8_pathWords27, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group8_pathWords27.checked 17903706599959 = true from checked_of_cells (cells := group8_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w70, none, some w2776, none, none,
  some w26, some w2, some w285, some w83, none, some w69, none, some w7017, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, some w694,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w700,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1665, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, none, none, some w2745, none, none, some w15210,
  none, some w1335, none, none, none, none, some w2744, none, none, some w15209, none, some w1348,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2601, none, some w1675, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11603,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w3645, none, none, some w4969, none, some w6869, none, none, none, none, some w4536, none,
  none, some w8411, none, some w10069, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w17956, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group8_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 581519909665, 0,
  701530412065, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 581519909650,
  0, 701530412050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 0, 0, 23207715617, 0, 0, 36850520865,
  0, 45507433249, 0, 0, 0, 0, 23207715602, 0, 0,
  36850520850, 0, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36946659173, 0, 45507420469, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433968248,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1450742817, 0, 0,
  2269750049, 0, 2740352033, 0, 0, 0, 0, 1450742802, 0,
  0, 2269750034, 0, 2740352018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2844213557, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group8_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706719007, group8_pathWords28, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group8_pathWords28.checked 17903706719007 = true from checked_of_cells (cells := group8_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w70, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w69, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, some w3389, some w1444, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w1616, some w5529, some w1465, some w607, some w1621, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2601, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, some w1923, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6870
]
private def group8_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 581519909665, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 581519909650,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 26752873505, 32367797025, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22708445970, 26752873490, 32367797010,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741471557
]⟩

private def group8_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706722847, group8_pathWords29, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords29.checked 17903706722847 = true from checked_of_cells (cells := group8_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w70, none, some w208, none, none,
  none, some w2, none, some w83, none, some w69, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w1597, some w3154, some w1444, some w15210,
  some w1646, some w1335, none, none, some w17, some w2879, some w1616, some w3271, some w1465, some w15209, some w1621, some w1348,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w3394, some w21, some w1066, some w160, some w1675, none, none, none, none, none, none,
  some w3835, some w23, some w1708, some w1923, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3645, none, none, some w4751, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w8464, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group8_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 581519909665, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 22708445985, 27792790305, 32367797025, 36850520865,
  40924177185, 45507433249, 0, 0, 15729124674, 19737760530, 22708445970, 27792790290, 32367797010,
  36850520850, 40924177170, 45507433234, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 36946724709, 40926122565, 45507420469, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 40923960150, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742817, 0, 0,
  2269471521, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2844213813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688824
]⟩

private def group8_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706723095, group8_pathWords30, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords30.checked 17903706723095 = true from checked_of_cells (cells := group8_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w70, none, some w208, none, none,
  none, some w2, none, some w83, none, some w69, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1597, some w1790, some w1444, some w1765,
  some w1646, some w1772, none, none, some w17, some w51, some w1616, some w1762, some w1465, some w1743, some w1621, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w2391, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1923, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, some w1917, none, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w6881
]
private def group8_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 581519909665, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 1699324705, 0,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213814
]⟩

private def group8_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706853911, group8_pathWords31, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group8_pathWords31.checked 17903706853911 = true from checked_of_cells (cells := group8_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, some w70, none, some w13, none, none,
  none, some w1797, some w136, some w2032, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2913,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w1156, some w7867, some w320, some w2810,
  some w80, some w973, none, none, some w17, some w273, some w1174, some w7866, some w328, some w2752, some w85, some w993,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w15321, some w1168, none, none, none, none, none, none,
  some w321, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23763, some w11093,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group8_pathWords32 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211885345, 27238417185, 31764095777, 36327498529,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211885330, 27238417170, 31764095762,
  36327498514, 40926266130, 45507494674, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41390589557, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1468613394, 1737048850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group8_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706989111, group8_pathWords32, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords32.checked 17903706989111 = true from checked_of_cells (cells := group8_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w70, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w825, none, none, none, none, none, none, some w34, some w7472, none, some w10463,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w2745, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w1477, some w273, some w2744, some w2971, some w328, some w2752, some w124, some w88,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w1582, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2601, some w1948, some w3172, none, none, none, none, none, none,
  some w232, some w90, some w18956, some w11567, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w1917, none, none, none, none, none, none, none, none, none, some w3376
]
private def group8_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386710, 0, 700638136150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23207715617, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729120274, 18648507154, 23207715602, 27737563922, 31764095762,
  36327498514, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41391572837, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572822, 43776575318, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1699324705, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699324690
]⟩

private def group8_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903707243039, group8_pathWords33, 3, [0, 1, 5]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords33.checked 17903707243039 = true from checked_of_cells (cells := group8_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w70, none, some w13, none, none,
  none, some w2, none, some w83, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w1560, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w1156, some w7867, some w320, some w2810,
  some w80, some w973, none, none, some w17, some w273, some w1174, some w7866, some w328, some w2752, some w85, some w993,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w5567, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12505, some w5210, none, none, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w4758, none, none,
  none, none, none, none, none, none, none, some w8440
]
private def group8_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211885345, 27238417185, 31764095777, 36327498529,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211885330, 27238417170, 31764095762,
  36327498514, 40926266130, 45507494674, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589782, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1468613409, 1737048865, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735884118
]⟩

private def group8_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903707243063, group8_pathWords34, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group8_pathWords34.checked 17903707243063 = true from checked_of_cells (cells := group8_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, none, some w11672, some w627, some w70, some w485, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w1547, none, none, none, none, some w8009, some w19473,
  none, none, some w62, none, none, none, none, none, none, some w8020, none, none,
  none, some w1961, none, none, none, none, none, none, some w8032, some w19616, none, some w32835,
  none, none, none, none, none, none, none, some w8045, none, some w325, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w10105, some w14890, some w274, some w1156, some w7867, some w320, some w2810,
  some w80, some w973, none, none, some w4767, some w273, some w1174, some w7866, some w328, some w2752, some w85, some w993,
  none, none, none, none, none, some w12866, some w2289, none, some w4799, some w13224, none, none,
  none, none, some w14981, some w11331, none, none, some w584, some w326, none, none, none, none,
  none, some w11333, some w9260, none, some w15270, some w19237, none, none, none, none, none, none,
  some w12924, some w7898, some w28336, some w1356, none, none, none, none, none, none, none, some w15146,
  some w2213, some w6185, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5210, some w11098, none, none, some w12668, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7785, none, none, some w5509, none, none, none, none,
  none, none, none, none, none, some w9184
]
private def group8_pathWords35 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 0, 443794757665, 508219267105, 581519909665, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727013884435, 0, 0, 0, 0, 371382631060, 435807140500,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444563958085, 0, 0, 0, 726974760805, 0, 0, 0, 0,
  0, 0, 515953562710, 558675608950, 0, 726974760790, 0, 0, 0,
  0, 0, 0, 0, 558675608935, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10860403249, 15724804129, 18648507169, 23211885345, 27238417185, 31764095777, 36327498529,
  40926266145, 45507494689, 0, 0, 15724799874, 18648507154, 23211885330, 27238417170, 31764095762,
  36327498514, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27737555475,
  31764087315, 0, 39819117075, 45438435859, 0, 0, 0, 0, 23490280084,
  27785247380, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27785406789, 32247097669, 0, 39779993445, 45436012389, 0, 0, 0,
  0, 0, 0, 32249648214, 34917225558, 39779993430, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 34917225559, 40837006695, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737048865, 1967760161,
  0, 0, 2739238945, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015442006, 0, 0, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843882583
]⟩

private def group8_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903711175207, group8_pathWords35, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords35.checked 17903711175207 = true from checked_of_cells (cells := group8_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, none, some w84, none, some w70, none, some w5099, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w1547, none, none, none, none, some w8009, some w19473,
  none, none, some w62, none, none, none, none, none, none, some w8020, none, some w15613,
  none, some w6222, none, none, none, none, none, none, some w8032, some w31230, some w260, some w32469,
  none, none, none, none, none, none, none, some w8045, none, some w1279, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w10105, some w14890, some w274, some w2745, some w2972, some w320, some w2810,
  some w6937, some w5048, none, none, some w4767, some w273, some w2744, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w12821, some w12866, some w2289, none, some w4799, some w13224, none, none,
  none, none, some w14981, some w11331, none, none, some w584, some w326, none, none, none, none,
  none, some w11333, some w9260, some w18546, some w1922, some w29261, none, none, none, none, none, none,
  some w12924, some w7898, some w3288, some w3411, none, none, none, none, none, none, none, some w15146,
  none, some w10316, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, some w23363, none, none,
  none, some w1917, none, some w4969, none, none, none, none, none, none, none, some w3376,
  none, some w8411, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17495
]
private def group8_pathWords36 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  727013884465, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727013884435, 0, 0, 0, 0, 371382631060, 435807140500,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444563958085, 0, 558675609445, 0, 700390655845, 0, 0, 0, 0,
  0, 0, 515953562710, 558675609430, 662249698390, 700390655830, 0, 0, 0,
  0, 0, 0, 0, 558675608935, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10860403249, 15724804129, 18648507169, 23207715617, 27737563937, 31764095777, 36327498529,
  39819117105, 45438367777, 0, 0, 15724799874, 18648507154, 23207715602, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23207707155, 27737555475,
  31764087315, 0, 39819117075, 45438435859, 0, 0, 0, 0, 23490280084,
  27785247380, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27785406789, 32247097669, 34958034789, 41390606149, 43797530469, 0, 0, 0,
  0, 0, 0, 32249648214, 34917225558, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 34917225559, 0, 43774415959, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 678730289, 0, 0, 0, 1699324705, 0,
  2269750049, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2269750034, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2184877142
]⟩

private def group8_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903711437319, group8_pathWords36, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group8_pathWords36.checked 17903711437319 = true from checked_of_cells (cells := group8_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, some w59, some w70, some w38, some w616, none, none,
  some w26, some w2, some w5057, none, some w422, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, some w5534, some w1444, some w188,
  some w1980, some w1404, none, none, some w17, some w51, some w1616, some w9232, some w1465, some w607, some w1997, some w3072,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23706, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group8_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 517983327265, 581519909665, 662372242465,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 0, 517983327250, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 27786908705, 32367797025, 36946990113,
  39819117345, 45503370273, 0, 0, 15729124674, 18630613554, 22708445970, 27786908690, 32367797010,
  36946990098, 39819117330, 45503370258, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1446548498, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group8_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714849311, group8_pathWords37, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords37.checked 17903714849311 = true from checked_of_cells (cells := group8_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, none, some w70, some w38, some w616, none, none,
  some w26, some w2, some w5057, none, none, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w1331, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1790, some w1995, some w1765,
  some w1980, some w1772, none, none, some w17, some w51, some w15, some w1762, some w2119, some w1743, some w1997, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2391, some w4170, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7774, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group8_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 0, 0, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27189080865, 31764087585, 36848431905,
  39819117345, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764087570,
  36848431890, 39819117330, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36844943205, 39763281765, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1419277074, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group8_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714976287, group8_pathWords38, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords38.checked 17903714976287 = true from checked_of_cells (cells := group8_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w84, none, some w70, some w38, some w616, none, none,
  some w26, some w2, some w5057, some w83, none, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w4439, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w7315, some w5534, some w1995, some w1818,
  some w1980, some w283, none, none, some w17, some w51, some w7314, some w9232, some w2119, some w903, some w1997, some w771,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2601, some w7393, some w15482, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, none, none, some w17901, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group8_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 434991899425, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 434991899410, 0, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23207707425, 27786908705, 31764087585, 36344994353,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23207707410, 27786908690, 31764087570,
  36344994354, 39819117330, 43896951826, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 40854701925, 45503039333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 0, 0, 2840036114, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group8_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903715107359, group8_pathWords39, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords39.checked 17903715107359 = true from checked_of_cells (cells := group8_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w84, none, some w70, some w38, some w616, none, none,
  none, some w2, none, some w83, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w7315, some w1790, some w1995, some w1765,
  some w1980, some w1772, none, none, some w17, some w51, some w7314, some w1762, some w2119, some w1743, some w1997, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w2391, some w2392, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, some w1703, none, none, none, some w8452, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group8_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 434991899425, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23207707425, 27189080865, 31764087585, 36848431905,
  39819117345, 45438366497, 0, 0, 15729124674, 18630613554, 23207707410, 27189080850, 31764087570,
  36848431890, 39819117330, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 40853718885, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 1699185441, 0,
  0, 0, 2840036129, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group8_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903715238423, group8_pathWords40, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group8_pathWords40.checked 17903715238423 = true from checked_of_cells (cells := group8_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w11, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, some w2147, some w1444, some w188,
  some w4615, some w1750, none, none, some w17, some w51, some w1616, some w2146, some w1465, some w607, some w9359, some w1749,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, some w1873, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w1796, none, none, none, none, none, none, none, none, some w337, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6045, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6870
]
private def group8_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 27787895585, 32367797025, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18630613554, 22708445970, 27787895570, 32367797010,
  36946990098, 41396175890, 45504357138, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418158866, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741471557
]⟩

private def group8_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723237919, group8_pathWords41, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group8_pathWords41.checked 17903723237919 = true from checked_of_cells (cells := group8_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w1597, some w2147, some w1444, some w3536,
  some w4615, some w1750, none, none, some w17, some w359, some w1616, some w2146, some w1465, some w3535, none, some w1749,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, some w882, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w509, some w1999,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, none, none, none, some w10096, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6870
]
private def group8_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22708445985, 27787895585, 32367797025, 36344275745,
  41396175905, 45504357153, 0, 0, 15729124674, 18916942610, 22708445970, 27787895570, 32367797010,
  36344275730, 0, 45504357138, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 0,
  0, 0, 2844025633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741471557
]⟩

private def group8_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723246103, group8_pathWords42, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords42.checked 17903723246103 = true from checked_of_cells (cells := group8_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w1516, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w1937, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1790, some w320, some w1765,
  some w2023, some w1772, none, none, some w17, some w51, some w15, some w1762, some w328, some w1743, some w2298, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2391, some w3408, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7774, none,
  none, none, none, some w25575, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4761
]
private def group8_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728069731105, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728066242405, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27189080865, 31764095777, 36848431905,
  40874963745, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 40874963730, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36844943205, 40871475045, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1419277074, 0,
  0, 0, 0, 2840097554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209477
]⟩

private def group8_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723364895, group8_pathWords43, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords43.checked 17903723364895 = true from checked_of_cells (cells := group8_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells44 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group8_pathWords44 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group8_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723368983, group8_pathWords44, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group8_pathWords44.checked 17903723368983 = true from checked_of_cells (cells := group8_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w84, some w132, some w70, none, some w11, none, none,
  some w26, some w2, some w1227, some w83, some w131, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w650, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w2745, some w2147, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w2744, some w2146, some w328, some w903, some w124, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2601, some w1948, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w1873, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  none, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7815
]
private def group8_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 434991899425, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371385279250, 434991899410, 508224447250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23207715617, 27787895585, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23207715602, 27787895570, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41391572837, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736867173
]⟩

private def group8_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723495967, group8_pathWords45, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords45.checked 17903723495967 = true from checked_of_cells (cells := group8_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w84, some w132, some w70, none, some w13, none, none,
  none, some w2, some w1227, some w83, some w131, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w2147, some w320, some w1818,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w2146, some w328, some w903, some w85, some w204,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4307, some w11093,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group8_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 434991899425, 508224447265, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 371385279250, 434991899410, 508224447250, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27787895585, 31764095777, 36344994353,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27787895570, 31764095762,
  36344994354, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 1737048850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group8_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723495991, group8_pathWords46, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords46.checked 17903723495991 = true from checked_of_cells (cells := group8_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w84, some w132, some w70, none, some w208, none, none,
  none, some w2, some w1227, some w83, some w131, some w69, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1597, some w2147, some w1444, some w188,
  some w1646, some w1750, none, none, some w17, some w51, some w1616, some w2146, some w1465, some w903, some w1621, some w1749,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w1066, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w882, some w1923, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6045, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6870
]
private def group8_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 434991899425, 508224447265, 581519909665, 0,
  728118944545, 0, 0, 0, 298089816850, 371385279250, 434991899410, 508224447250, 581519909650,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22708445985, 27787895585, 32367797025, 36946990113,
  40924177185, 45504357153, 0, 0, 15729124674, 18630613554, 22708445970, 27787895570, 32367797010,
  36344994354, 40924177170, 45504357138, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418158866, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741471557
]⟩

private def group8_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723500055, group8_pathWords47, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords47.checked 17903723500055 = true from checked_of_cells (cells := group8_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w84, some w132, some w70, none, some w1516, none, none,
  none, some w2, some w1227, some w83, some w131, some w69, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2745, some w1790, some w320, some w1765,
  some w2023, some w1772, none, none, some w17, some w51, some w2744, some w1762, some w328, some w1743, some w2298, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w2391, some w3408, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7774, some w6842,
  none, none, none, some w8459, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6048, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w14775
]
private def group8_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 434991899425, 508224447265, 581519909665, 0,
  728069731105, 0, 0, 0, 298089816850, 371385279250, 434991899410, 508224447250, 581519909650,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23207715617, 27189080865, 31764095777, 36848431905,
  40874963745, 45438366497, 0, 0, 15729124674, 18630613554, 23207715602, 27189080850, 31764095762,
  36848431890, 40874963730, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1419277074, 1699246866,
  0, 0, 0, 2844029714, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731893317, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2742588502
]⟩

private def group8_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723627031, group8_pathWords48, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords48.checked 17903723627031 = true from checked_of_cells (cells := group8_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w9427, some w132, some w70, none, some w13, none, none,
  none, some w2, some w1227, some w9426, some w131, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w178, none, none, none, none, none, none, some w5, some w185, some w1986, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w1156, some w7867, some w320, some w2810,
  some w80, some w973, none, none, some w17, some w273, some w1174, some w7866, some w328, some w2752, some w85, some w993,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6156, some w5857, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4307, some w11084,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group8_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 435809788705, 508224447265, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 371385279250, 435809788690, 508224447250, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211885345, 27238417185, 31764095777, 36327498529,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211885330, 27238417170, 31764095762,
  36327498514, 40926266130, 45507494674, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391785814, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 1702380306,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group8_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723758135, group8_pathWords49, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords49.checked 17903723758135 = true from checked_of_cells (cells := group8_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w1228, some w9427, some w132, some w70, none, some w11, none, none,
  none, some w1797, some w1227, some w9426, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2913,
  some w196, some w178, none, none, none, none, none, none, some w5, some w185, some w1986, some w2230,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w18223, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w18222, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w1484, some w734, none, none, none, none, none, none,
  some w321, some w23, some w6156, some w5857, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, some w11098, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4968, some w4974, none, none, none, none, none, none,
  none, none, none, some w5216
]
private def group8_pathWords50 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 371385279265, 435809788705, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 302116348690, 371385279250, 435809788690, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23459373857, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23459373842, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41391785814, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 1967760161,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334, 2309165638, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263
]⟩

private def group8_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723766295, group8_pathWords50, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords50.checked 17903723766295 = true from checked_of_cells (cells := group8_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w9427, some w132, some w70, none, some w1516, none, none,
  none, some w2, some w1227, some w9426, some w131, some w69, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, some w185, some w1986, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14983, some w1790, some w320, some w1765,
  some w2023, some w10360, none, none, some w17, some w273, some w14982, some w1762, some w328, some w1743, some w2298, some w11620,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w2391, some w3408, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6048, none, none, some w2068, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group8_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 435809788705, 508224447265, 581519909665, 0,
  728069731105, 0, 0, 0, 298089816850, 371385279250, 435809788690, 508224447250, 581519909650,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23492928289, 27189080865, 31764095777, 36848431905,
  40874963745, 45504361249, 0, 0, 15729124674, 18648507154, 23492928274, 27189080850, 31764095762,
  36848431890, 40874963730, 45504361234, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731893317, 0, 0, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group8_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723889175, group8_pathWords51, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group8_pathWords51.checked 17903723889175 = true from checked_of_cells (cells := group8_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w9427, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, some w9426, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w178, none, none, none, none, none, none, some w5, some w1560, some w1986, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w2745, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w2744, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w734, none, none, none, none, none, none,
  some w96, some w23, some w5567, some w5857, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w1917, none, none, none, none, none, none, none, none, none, some w3376
]
private def group8_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 435809788705, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 435809788690, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249441110, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23207715617, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23207715602, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589782, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1699324705, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699324690
]⟩

private def group8_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903724020247, group8_pathWords52, 3, [0, 1, 5]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords52.checked 17903724020247 = true from checked_of_cells (cells := group8_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1228, none, some w132, some w70, some w485, some w13, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1961, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w2147, some w320, some w1818,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w2146, some w328, some w903, some w85, some w204,
  none, none, none, none, some w280, none, some w2289, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w15270, some w19237, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11108, some w250, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17489, some w1307, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group8_pathWords53 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726974760805, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27787895585, 31764095777, 36344994353,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27787895570, 31764095762,
  36344994354, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 0,
  31764087315, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 39779993445, 45436012389, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2018091809,
  2271560481, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2182301031, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group8_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903727428151, group8_pathWords53, 3, [0, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group8_pathWords53.checked 17903727428151 = true from checked_of_cells (cells := group8_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w1228, some w84, some w132, some w70, none, some w5099, none, none,
  none, some w2, some w1227, some w83, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w1547, none, none, none, none, some w8009, none,
  none, none, some w62, none, none, none, none, none, none, some w8020, none, some w15613,
  some w7491, some w6222, none, none, none, none, none, none, some w8032, none, some w260, none,
  none, none, none, none, none, none, none, some w8045, some w1163, some w1279, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2745, some w2147, some w320, some w1818,
  some w6937, some w5048, none, none, some w4767, some w51, some w2744, some w2146, some w328, some w903, none, none,
  none, none, none, none, some w12821, none, some w2289, none, some w4799, some w10351, none, none,
  none, none, some w26479, some w11331, none, none, some w584, some w326, none, none, none, none,
  none, some w11333, some w9260, some w18546, some w1922, some w19069, none, none, none, none, none, none,
  some w12924, some w7898, some w3288, some w3411, none, none, none, none, none, none, none, some w27532,
  some w18966, some w4379, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, none, some w25574, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14752
]
private def group8_pathWords54 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371385279265, 434991899425, 508224447265, 581519909665, 0,
  727013884465, 0, 0, 0, 298089816850, 371385279250, 434991899410, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727013884435, 0, 0, 0, 0, 371382631060, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444563958085, 0, 558675609445, 662249686885, 700390655845, 0, 0, 0, 0,
  0, 0, 515953562710, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 558675608935, 662249686375, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23207715617, 27787895585, 31764095777, 36344994353,
  39819117105, 45438367777, 0, 0, 15724799874, 18630613554, 23207715602, 27787895570, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 0, 23207707155, 0,
  31764087315, 0, 39819117075, 45438367779, 0, 0, 0, 0, 23211424404,
  27785247380, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27785406789, 32247097669, 34958034789, 41390606149, 43774396261, 0, 0, 0,
  0, 0, 0, 32249648214, 34917225558, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 34958034279, 41392031079, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 0, 2840035889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735900485
]⟩

private def group8_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903727690247, group8_pathWords54, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group8_pathWords54.checked 17903727690247 = true from checked_of_cells (cells := group8_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1228, some w9427, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, some w9426, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, some w178, none, none, none, none, none, none, some w5, some w185, some w1986, some w2230,
  none, none, none, none, none, none, none, some w6, some w1163, some w1279, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w10105, some w414, some w274, some w14983, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w14982, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w2595, some w2289, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w4009, none, none, none, none, none, none, none, some w286,
  some w7403, some w10316, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917
]
private def group8_pathWords55 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371385279265, 435809788705, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 435809788690, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10860403249, 15729120289, 18648507169, 23492928289, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23492928274, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  31764087315, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390605399, 43774415959, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705
]⟩

private def group8_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903727952407, group8_pathWords55, 3, [0, 5]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group8_pathWords55.checked 17903727952407 = true from checked_of_cells (cells := group8_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, some w38, some w616, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w1331, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2147, some w1995, some w1818,
  some w1980, some w283, none, none, some w17, some w51, some w15, some w2146, some w2119, some w903, some w1997, some w771,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, none, some w4170, some w15453, none, none, none, none, none, none,
  some w232, some w90, some w1873, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  none, none, some w398, some w6872, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24575, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group8_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 662372242465,
  727013884705, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726958049125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27787895585, 31764087585, 36344994353,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27787895570, 31764087570,
  36344994354, 39819117330, 43896951826, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 39763281765, 45433980773, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  0, 0, 2557891602, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2484307813, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group8_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903731622431, group8_pathWords56, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group8_pathWords56.checked 17903731622431 = true from checked_of_cells (cells := group8_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, some w38, some w616, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1597, some w2147, some w1444, some w188,
  some w1980, some w1750, none, none, some w17, some w51, some w1616, some w2146, some w1465, some w903, some w1997, some w1749,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w1796, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, none, none, some w4544, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4121, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group8_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22708445985, 27787895585, 32367797025, 36946990113,
  39819117345, 45504357153, 0, 0, 15729124674, 18630613554, 22708445970, 27787895570, 32367797010,
  36344994354, 39819117330, 45504357138, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 0,
  0, 2554684193, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882949, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group8_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903731626519, group8_pathWords57, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords57.checked 17903731626519 = true from checked_of_cells (cells := group8_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, some w38, some w1516, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1790, some w1995, some w1765,
  some w2023, some w1772, none, none, some w17, some w51, some w15, some w1762, some w2119, some w1743, some w2298, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w2391, some w3408, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, none, none, none, some w8423, some w17902, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group8_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 662372242465,
  728069731105, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27189080865, 31764087585, 36848431905,
  40874963745, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764087570,
  36848431890, 40874963730, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 0, 0,
  0, 2488693537, 2840097569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group8_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903731753495, group8_pathWords58, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords58.checked 17903731753495 = true from checked_of_cells (cells := group8_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w84, some w132, some w70, some w38, some w616, none, none,
  none, some w2, some w1227, some w83, some w131, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w568, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w7315, some w2147, some w1995, some w1818,
  some w1980, some w283, none, none, some w17, some w51, some w7314, some w2146, some w2119, some w903, some w1997, some w3689,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w5874, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8385, none, none, none, some w193, some w8452, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14685, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group8_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 434991899425, 508224447265, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 371385279250, 434991899410, 508224447250, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23207707425, 27787895585, 31764087585, 36344994353,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23207707410, 27787895570, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45503104869, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450476321, 0, 0,
  0, 2557891617, 2840036129, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2553431909, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group8_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903731884567, group8_pathWords59, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords59.checked 17903731884567 = true from checked_of_cells (cells := group8_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1228, none, some w132, some w70, some w38, some w616, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1331, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w2147, some w1995, some w1818,
  some w1980, some w283, none, none, some w17, some w51, some w15, some w2146, some w2119, some w903, some w1997, some w3689,
  none, none, none, none, some w280, none, some w2289, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w7428, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w1702, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, some w7808
]
private def group8_pathWords60 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27787895585, 31764087585, 36344994353,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27787895570, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 0,
  31764087315, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45435029349, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1418306337, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586912837
]⟩

private def group8_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903735816727, group8_pathWords60, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group8_pathWords60.checked 17903735816727 = true from checked_of_cells (cells := group8_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w299, some w2907, some w70, none, some w2776, none, none,
  some w26, some w2, some w285, some w298, some w2834, some w69, none, some w7017, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, some w813, some w7509,
  none, none, none, none, none, none, none, some w39, none, some w8083, none, none,
  none, none, none, none, none, none, some w47, some w1665, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, none, none, none, none, some w320, some w1818,
  none, some w141, none, none, none, none, none, none, some w328, some w903, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3667,
  none, some w3415, none, none, none, none, none, none, none, none, none, some w11603,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, none, some w10005, some w6401, none, some w17802, none, none, none, none, none, none,
  some w14600, some w10013, none, some w25174, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24379, none, some w25545, none, none, none, none, none, none,
  none, none, none, some w17895
]
private def group8_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444617827105, 508292641345, 581519909665, 0,
  701530412065, 0, 0, 251665994770, 298089816850, 371390558530, 444617827090, 508292641090, 581519909650,
  0, 701530412050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726958037110, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638135655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 0, 0, 0, 0, 31764095777, 36344994353,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 31764095762,
  36344994354, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 0, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433968248,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 0, 2022986529,
  2236195617, 0, 2740491297, 0, 0, 0, 0, 0, 0,
  2022986514, 2236195602, 0, 2740491282, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302752103, 0, 2839623015,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679832
]⟩

private def group8_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740011295, group8_pathWords61, 2, [0, 1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group8_pathWords61.checked 17903740011295 = true from checked_of_cells (cells := group8_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3181, some w299, some w59, some w70, some w695, some w1912, none, none,
  some w26, some w2, some w30474, some w298, some w422, some w69, some w6574, some w1911, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w309, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, some w2806, some w1444, some w188,
  some w11469, some w41, none, none, some w17, some w51, some w1616, some w7318, some w1465, some w607, some w11468, some w88,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, none, some w7432, none, none, none, none,
  none, some w239, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w2303, none, none, none, none, none, none, none, some w268,
  some w2393, some w9408, none, none, none, none, none, none, none, none, some w337, some w13223,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17428, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6426
]
private def group8_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 379940672545, 444617827105, 517983327265, 581519909665, 662338819105,
  727015973665, 0, 0, 251665994770, 298089816850, 379940672530, 444617827090, 517983327250, 581519909650,
  662338819090, 727015973650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 26752865313, 32367797025, 36946990113,
  39821206305, 45507564577, 0, 0, 15729124674, 18630613554, 22708445970, 26752865298, 32367797010,
  36946990098, 39821206290, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 0, 45505458708, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40890405735, 45505319783, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45434877528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985516562, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839679847
]⟩

private def group8_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740015135, group8_pathWords62, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group8_pathWords62.checked 17903740015135 = true from checked_of_cells (cells := group8_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3181, some w299, some w59, some w70, some w695, some w1912, none, none,
  none, some w2, none, some w298, none, some w69, none, some w1911, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w7509,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w1597, some w3154, some w1444, some w188,
  some w11469, some w141, none, none, some w17, some w2879, some w1616, some w3271, some w1465, some w903, some w11468, some w142,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w162, some w2550, none, none, none, none,
  none, some w3394, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w3835, some w23, some w18818, some w2303, none, none, none, none, none, none, none, some w3667,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w4169, some w13223,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, some w772, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w17895, none, none, none, none, none, none, none, none,
  none, some w17806
]
private def group8_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 379940672545, 444617827105, 517983327265, 581519909665, 662338819105,
  727015973665, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 727015973650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726958037110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 22708445985, 27792790305, 32367797025, 36946990113,
  39821206305, 45507564321, 0, 0, 15729124674, 19737760530, 22708445970, 27792790290, 32367797010,
  36344994354, 39821206290, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926261540, 45505458468, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 39763269750, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45434877528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 2557891361, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2839679832, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741470537
]⟩

private def group8_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740015383, group8_pathWords63, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords63.checked 17903740015383 = true from checked_of_cells (cells := group8_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch56 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group8_seed0, group8_seed1, group8_seed2, group8_seed3, group8_seed4, group8_seed5, group8_seed6, group8_seed7, group8_seed8, group8_seed9, group8_seed10, group8_seed11, group8_seed12, group8_seed13, group8_seed14, group8_seed15, group8_seed16, group8_seed17, group8_seed18, group8_seed19, group8_seed20, group8_seed21, group8_seed22, group8_seed23, group8_seed24, group8_seed25, group8_seed26, group8_seed27, group8_seed28, group8_seed29, group8_seed30, group8_seed31, group8_seed32, group8_seed33, group8_seed34, group8_seed35, group8_seed36, group8_seed37, group8_seed38, group8_seed39, group8_seed40, group8_seed41, group8_seed42, group8_seed43, group8_seed44, group8_seed45, group8_seed46, group8_seed47, group8_seed48, group8_seed49, group8_seed50, group8_seed51, group8_seed52, group8_seed53, group8_seed54, group8_seed55, group8_seed56, group8_seed57, group8_seed58, group8_seed59, group8_seed60, group8_seed61, group8_seed62, group8_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
