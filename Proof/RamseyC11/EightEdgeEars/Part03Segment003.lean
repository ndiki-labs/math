module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment002


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group5_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, none, some w3323, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, none, some w946, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1313, some w188,
  some w1646, some w41, none, none, some w17, some w121, some w203, some w1232, some w254, none, some w1621, some w3692,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w165, none, none, none, none,
  none, some w191, some w21, some w2338, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w7388, some w1923, none, none, none, none, none, none, none, some w272,
  some w10264, some w13240, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10035, some w6881, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group5_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 0, 662336469025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031782215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32366810145, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 32373957954,
  0, 40924177170, 45507434034, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479440470, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40837014855, 45502129479, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557747510, 2844213814, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group5_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637175319, group5_pathWords0, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group5_pathWords0.checked 17902637175319 = true from checked_of_cells (cells := group5_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w143, none, none, some w117, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w211, some w127,
  some w1101, some w6592, none, none, none, none, none, none, some w5, none, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w7856, some w1216, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w7855, some w1232, none, none, none, some w456,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w871, some w7389, some w2126, none, none, none, none, none, none,
  some w321, some w23, some w7404, some w29757, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w10025, some w7817, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23160460065, 27186991905, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23160460050, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 39479440965, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390606150, 45417137990, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2468902469, 2737337925, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group5_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637179415, group5_pathWords1, 3, [4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group5_pathWords1.checked 17902637179415 = true from checked_of_cells (cells := group5_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w659, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, none, none, some w456,
  none, none, none, some w1419, some w2074, some w10139, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w1692, some w1922, some w7985, none, none, none, none, none, none,
  some w222, some w23, some w4611, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 18630216099, 23207250339, 27186596259,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650949, 41390606149, 45417137989, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390601302, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group5_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637236759, group5_pathWords2, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group5_pathWords2.checked 17902637236759 = true from checked_of_cells (cells := group5_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w7512,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w5816, none,
  some w80, some w973, none, none, some w17, some w121, some w15, some w303, some w1619, none, some w85, some w993,
  none, none, none, none, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2025, some w1356, none, none, none, none, none, none, none, some w286,
  some w35, some w6185, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, some w3513, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, none, none, some w926, none, none, none, none,
  none, none, none, none, none, some w8448
]
private def group5_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728031774070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763699745, 0,
  40926266145, 45507494689, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 31763704194,
  0, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390606166, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 2023371809,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 0, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570071
]⟩

private def group5_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637433399, group5_pathWords3, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group5_pathWords3.checked 17902637433399 = true from checked_of_cells (cells := group5_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w303, none, none, none, some w456,
  none, none, none, some w1419, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2025, some w1949, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6062, some w6859, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7799, some w2018, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group5_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 0, 43914847554, 0, 0, 0, 18630216099, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390606166, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301785684, 2467460692, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448184,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group5_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637498903, group5_pathWords4, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords4.checked 17902637498903 = true from checked_of_cells (cells := group5_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells5 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w1921, some w2399, none, none, none, none,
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
private def group5_pathWords5 : PathTable 10 := ⟨#[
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
  36947060034, 0, 43914847554, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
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

private def group5_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637564439, group5_pathWords5, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group5_pathWords5.checked 17902637564439 = true from checked_of_cells (cells := group5_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, none, none, some w456,
  none, none, none, none, some w2074, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w2338, some w1922, some w7985, none, none, none, none, none, none,
  some w222, some w23, some w7388, some w3411, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  none, some w2425, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group5_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 0, 23207250339, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390606149, 45417137989, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479440470, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 0, 1702400801, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group5_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637695511, group5_pathWords6, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group5_pathWords6.checked 17902637695511 = true from checked_of_cells (cells := group5_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, none, some w1561, some w117, none, none,
  none, some w2, none, none, none, none, some w1396, some w6593, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w8727, some w32817, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w7018, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, some w116, none, none, none, none,
  some w79, some w41, none, none, none, some w121, none, none, none, none, some w8566, some w2026,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w28314, some w8600, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, some w2525,
  none, none, none, none, some w193, some w1119, none, none, none, some w6837, none, none,
  none, none, some w24547, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14675, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group5_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 0, 662268372865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 726680429890, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662255920420, 726680429860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 18630611745, 0, 0, 0, 0,
  40926265905, 45507564577, 0, 0, 0, 18630611730, 0, 0, 0,
  0, 39485662530, 43780629826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 39485662500, 43780629796, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 1164413233, 0, 0, 0,
  0, 2557891617, 2844222753, 0, 0, 0, 1164411186, 0, 0,
  0, 0, 2467853906, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2467853908, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group5_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902634812055, group5_pathWords7, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group5_pathWords7.checked 17902634812055 = true from checked_of_cells (cells := group5_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w2555, none, some w1561, some w117, none, none,
  none, some w2, none, none, none, none, some w1396, some w6593, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w598, some w3329, none, none, none, none, none, some w4, none, none,
  some w9485, some w32816, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w7018, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, none, none, none,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, none, none, some w9353, some w29764, none, none, none, none,
  none, none, none, none, some w28313, some w10320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  some w1106, none, none, none, some w193, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7775, none, none, none, some w24546, some w12654,
  none, none, none, none, none, none, none, none, some w24552, some w25233, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508217764225, 0, 662268372865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 726680429890, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662255919685, 726680429125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 0, 0, 0,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 0, 0, 41390994980, 45417526820, 0, 0, 0, 0,
  0, 0, 0, 0, 39485661765, 43780629061, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 1450742561, 0, 0,
  0, 2557891617, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709796, 0, 0, 0, 2467853860, 2736289316, 0, 0, 0,
  0, 0, 0, 0, 0, 2468448101, 2744652357, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group5_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902634813975, group5_pathWords8, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group5_pathWords8.checked 17902634813975 = true from checked_of_cells (cells := group5_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w2555, none, some w1561, some w117, none, none,
  none, some w2, none, none, none, none, some w1396, some w6593, none, none, none, some w10378,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w598, some w19888, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w7492, some w19930,
  none, none, none, none, none, none, none, some w6, none, some w7018, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w18432, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, some w8566, some w2026,
  none, none, none, some w26170, some w10130, some w2167, some w15078, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w7954, some w19219, none, none, none, none, none, none,
  some w222, some w23, some w18807, some w11585, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9123, none, none, some w926, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508217764225, 0, 662268372865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 726680429890, 0, 0, 0, 298082994595, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662265427540, 702631016020, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662255903830, 726680413270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763609985, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 39485662530, 43780629826, 0, 0, 0, 18630187155, 23205087651, 27181287843,
  31763601555, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390993989, 45417525829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39485645910, 43914437718, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2014520406, 0, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902634877463, group5_pathWords9, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords9.checked 17902634877463 = true from checked_of_cells (cells := group5_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, some w107, some w1561, some w117, none, none,
  none, some w2, none, none, none, none, some w1396, some w11777, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w11776, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w11751, some w91,
  none, none, none, none, none, none, none, some w6, none, some w7018, none, none,
  none, none, none, none, none, none, some w11750, some w32827, none, none, none, none,
  none, none, none, none, none, some w13464, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w4570, some w18432, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w13088, some w2026,
  none, none, none, none, none, some w2167, some w15078, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w13086, some w15477, none, none, none, none,
  none, some w191, some w21, none, some w11528, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w15403, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w28327, some w13190,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group5_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 591152960545, 662268372865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 728017364290, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 728016057940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662356173910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346520, 726778855960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064894345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181427073, 31763609985, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 40822596930, 43780629826, 0, 0, 0, 0, 0, 27181287843,
  31763601555, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40821290580, 45501085268, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41397260869, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 43880883286, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39584088600, 43879055896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group5_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902634942999, group5_pathWords10, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group5_pathWords10.checked 17902634942999 = true from checked_of_cells (cells := group5_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, none, some w354, some w2405, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, none, none,
  some w3091, some w15750, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, some w11779, none, none,
  none, none, none, none, none, none, some w2922, some w11771, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w12759, some w130, some w116, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w1273, some w2815, some w142,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w15113, some w4165, some w684, some w13248, none, none, none, none,
  none, some w773, some w86, none, some w15266, some w919, none, none, none, none, none, none,
  some w12938, some w3843, none, some w11616, none, none, none, none, none, none, none, some w13012,
  some w11473, some w11600, none, none, none, none, none, none, none, none, some w13072, some w3685,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  none, none, none, none, none, some w11228, none, none, none, none, none, none,
  none, none, none, some w4978
]
private def group5_pathWords11 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662372229445, 726796738885, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 728052798055, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 726742935160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326979905, 15729124673, 18630611745, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36946658658, 39601984530, 45507564306, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366748180, 36946928148, 40926261780, 45503308308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39601971525, 45507551541, 0, 0, 0,
  0, 0, 0, 32366739750, 36946919718, 0, 45503299878, 0, 0,
  0, 0, 0, 0, 0, 36831498855, 40858030695, 45421433447, 0,
  0, 0, 0, 0, 0, 0, 0, 39548167800, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 0, 0, 0,
  0, 0, 2843956769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2843956242
]⟩

private def group5_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641105679, group5_pathWords11, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group5_pathWords11.checked 17902641105679 = true from checked_of_cells (cells := group5_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w730, none, some w793, none, some w354, some w2405, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w9441, none,
  some w3091, some w15750, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w5546, some w1067,
  some w2344, some w5875, none, none, some w613, some w121, some w15, none, some w7889, some w1273, some w2815, some w771,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w11385, some w1109, some w4818, some w19232, none, none, none, none,
  none, some w773, some w86, some w9316, some w15266, some w5042, none, none, none, none, none, none,
  some w832, some w90, none, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, some w398, some w14810, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4545, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group5_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517982995810, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983068485, 0, 662372229445, 726796738885, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  41398265153, 45503112513, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366478690,
  36946658658, 39601984530, 43896951826, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32373941780, 36946712148, 41398264340, 45424796180, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946731333, 39601971525, 43896938821, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 2557891602, 2839049746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878597, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group5_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641106447, group5_pathWords12, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group5_pathWords12.checked 17902641106447 = true from checked_of_cells (cells := group5_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, none, some w38, some w847, none, none,
  some w26, some w2, some w285, none, some w422, none, some w354, some w2405, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w1313, some w188,
  some w1298, some w1404, none, none, some w613, some w121, some w15, some w1035, some w3159, some w607, some w2815, some w3072,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w546, none, none, none, none,
  none, some w773, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w832, some w90, none, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, some w806
]
private def group5_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 0, 662372242465,
  726796751905, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 32366810130,
  36946990098, 39601984530, 45503370258, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222226
]⟩

private def group5_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641107487, group5_pathWords13, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group5_pathWords13.checked 17902641107487 = true from checked_of_cells (cells := group5_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w422, none, some w354, some w2405, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2835, none,
  some w3091, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w5546, some w1067,
  some w2344, some w5875, none, none, some w613, some w121, some w15, none, some w3159, some w607, some w2815, some w3072,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w3401, some w266, some w4818, some w546, none, none, none, none,
  none, some w773, some w86, some w3540, some w564, some w19286, none, none, none, none, none, none,
  some w832, some w90, none, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, some w5779, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17644, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 662372229445, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  41398265153, 45503112513, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366810130,
  36946990098, 39601984530, 45503370258, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32373957140, 36946650708, 41398264340, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946977093, 40926126405, 45503357253, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 2553697298, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2553684293, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group5_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641109519, group5_pathWords14, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group5_pathWords14.checked 17902641109519 = true from checked_of_cells (cells := group5_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, none, some w38, some w847, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, some w9505, none, none,
  none, none, none, none, none, none, some w1512, some w7021, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w9196, some w150, some w116, some w1319, none, none, none,
  some w1298, some w283, none, none, some w17, some w121, some w1412, none, none, none, some w267, some w1852,
  none, none, none, some w522, some w5241, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w352, some w4599, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, some w871, some w13145, some w29785, none, none, none, none, none, none,
  some w321, some w2759, none, some w13242, none, none, none, none, none, none, none, some w376,
  some w13089, some w2000, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w17197, none, some w295,
  some w2203, none, none, none, none, none, none, none, none, some w1498, some w5481, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990
]
private def group5_pathWords15 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 728048489575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 726673999480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006006065, 15442793505, 18630611745, 22657143585, 0, 0, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 17807411619, 22085601699, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36946650468, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650213, 41398264869, 45424796709, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 45503030598, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853722215, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 625375281, 0, 1164411681, 1416069921, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1416069906, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476
]⟩

private def group5_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641111703, group5_pathWords15, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group5_pathWords15.checked 17902641111703 = true from checked_of_cells (cells := group5_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, none, some w38, some w847, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, none, none,
  some w1298, some w283, none, none, some w17, some w121, some w1412, none, none, none, some w267, some w1852,
  none, none, none, none, some w319, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1481, some w266, none, some w2220, none, none, none, none,
  none, some w191, some w21, some w2813, some w1577, some w6527, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  some w2203, none, none, none, none, none, none, none, none, some w1498, some w5481, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990
]
private def group5_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 0, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 0, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650693, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 1416069921, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1416069906, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476
]⟩

private def group5_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641113623, group5_pathWords16, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group5_pathWords16.checked 17902641113623 = true from checked_of_cells (cells := group5_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, some w38, some w847, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w1412, none, some w254, none, some w267, some w1852,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3965
]
private def group5_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570087
]⟩

private def group5_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641115671, group5_pathWords17, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords17.checked 17902641115671 = true from checked_of_cells (cells := group5_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, none, some w6136,
  some w80, some w283, none, none, some w17, some w121, some w15, some w1550, none, some w1199, some w85, some w204,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w1766, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group5_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 0, 36830537505,
  40926266145, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 40853730900, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group5_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641168951, group5_pathWords18, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group5_pathWords18.checked 17902641168951 = true from checked_of_cells (cells := group5_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w7959, some w2220, none, none, none, none,
  none, some w191, some w21, some w284, some w1577, some w6527, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w12577, none, some w14811,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w2285, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group5_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 41398249044, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2301699668, 0, 2839049764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group5_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641170967, group5_pathWords19, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group5_pathWords19.checked 17902641170967 = true from checked_of_cells (cells := group5_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w549, some w354, some w2405, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, some w2185, some w15748,
  none, none, none, none, none, none, none, some w2094, none, some w6598, none, none,
  none, none, none, none, none, none, some w2268, some w10475, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w10104, some w130, some w116, some w14, none, some w1503, some w4160,
  some w5028, some w4828, none, none, some w613, some w121, some w15, some w4993, some w3159, some w607, some w2815, some w3072,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w773, some w86, some w13014, some w564, some w13222, none, none, none, none, none, none,
  some w832, some w90, some w15264, some w679, none, none, none, none, none, none, none, some w11433,
  some w8571, some w10349, none, none, none, none, none, none, none, none, some w11467, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8403, some w7268, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24209, none, some w12673, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group5_pathWords20 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591146538610,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 726796473430, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 728053924135, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 726760952440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612860225, 15729124673, 18630611745, 23211909921, 0, 32373957953, 36828570945,
  40921949505, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 32366810130,
  36946990098, 39601984530, 45503370258, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36832747845, 40926126405, 45422682437, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39601706070, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36832624935, 40859156775, 45422559527, 0,
  0, 0, 0, 0, 0, 0, 0, 39566185080, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2016826386, 2302039058, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2204451111, 0, 2741322023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group5_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641173007, group5_pathWords20, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group5_pathWords20.checked 17902641173007 = true from checked_of_cells (cells := group5_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, none, some w38, some w847, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w8090, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w1969, none, none,
  some w1298, some w283, none, none, some w17, some w121, some w1412, none, none, none, some w267, some w1852,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w1285, some w1766, some w1526, none, none, none, none,
  none, some w191, some w21, some w7370, some w11472, some w10344, none, none, none, none, none, none,
  some w321, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w2203, none, none, none, none, some w4552, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, none, some w3813,
  none, none, none, none, none, none, none, none, none, some w1194
]
private def group5_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728048498245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181680945, 0, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 40853730900, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827199045, 40853730885, 45417133637, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1416069921, 0, 0,
  0, 0, 2743559201, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843939397
]⟩

private def group5_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641177111, group5_pathWords21, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group5_pathWords21.checked 17902641177111 = true from checked_of_cells (cells := group5_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w845, none, some w549, some w354, some w2405, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w2622, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w10434, some w2185, some w15748,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, some w4160,
  some w5024, some w4828, none, none, some w613, some w121, some w15, some w5249, none, some w6135, some w2815, some w771,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w4595, some w3999, some w4623, none, none, none, none,
  none, some w773, some w86, some w13037, some w3289, some w19231, none, none, none, none, none, none,
  some w832, some w90, some w15264, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group5_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 591146538610,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 728049481300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147766870, 662371963990, 726796473430, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 36828570945,
  40855102785, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 0,
  36827321970, 39601984530, 43896951826, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36828182100, 40854713940, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946735429, 41398247749, 45424779589, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39601706070, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group5_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641201679, group5_pathWords22, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group5_pathWords22.checked 17902641201679 = true from checked_of_cells (cells := group5_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, some w38, some w847, none, none,
  none, some w2, none, none, none, some w745, none, some w4213, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w2622, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3442, some w32828,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, some w116, none, none, none, some w9305,
  none, some w283, none, none, none, some w121, none, none, none, some w8543, none, some w8619,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4595, none, some w4623, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  none, none, none, some w751, none, some w5225, none, none, none, some w1498, none, none,
  none, some w24204, none, some w14758, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14618, none, some w25536,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group5_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728048821570, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 728049481300, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662371902550, 726796411990, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 18630611745, 0, 0, 0, 36828370545,
  0, 43896951841, 0, 0, 0, 18630611730, 0, 0, 0,
  36827522370, 0, 45417456962, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36828182100, 0, 45418116692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 0, 0, 0,
  2271560241, 0, 2737067633, 0, 0, 0, 1164411666, 0, 0,
  0, 2199348546, 0, 2736219458, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2200008276, 0, 2839048484, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group5_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641136151, group5_pathWords23, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group5_pathWords23.checked 17902641136151 = true from checked_of_cells (cells := group5_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, none, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w1555, some w6186, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5214, some w6408, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group5_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 0, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 41398265124, 45503440164, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2205570081, 2474005537, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group5_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641234583, group5_pathWords24, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords24.checked 17902641234583 = true from checked_of_cells (cells := group5_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, none, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w2220, none, none, none, none,
  none, some w191, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5214, some w6408, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 0, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2205570081, 2474005537, 2742440993, 0, 0, 0, 0, 0, 0,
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

private def group5_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641236503, group5_pathWords25, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group5_pathWords25.checked 17902641236503 = true from checked_of_cells (cells := group5_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1483, some w1404, none, none, some w17, some w121, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3131, some w6059, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7265, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group5_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2016826401,
  2268484641, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199012711, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group5_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641238551, group5_pathWords26, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords26.checked 17902641238551 = true from checked_of_cells (cells := group5_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w636, none, some w473, some w354, some w3451, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w2698, some w2185, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, some w4160,
  some w5024, some w4828, none, none, some w613, some w121, some w15, some w4993, none, some w3991, some w4601, some w3859,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w1285, some w1766, some w1526, none, none, none, none,
  none, some w773, some w86, some w4166, some w3289, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w12559, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group5_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 662371963990, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 36828570945,
  40855102785, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 0,
  36833743890, 40860275730, 45423678482, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 40853730900, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36947042629, 41398247749, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2205570066, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group5_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641299983, group5_pathWords27, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group5_pathWords27.checked 17902641299983 = true from checked_of_cells (cells := group5_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w1766, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w5214, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9130, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group5_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 40853730900, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2205570081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2199025236, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group5_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641299991, group5_pathWords28, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords28.checked 17902641299991 = true from checked_of_cells (cells := group5_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, none, some w38, some w847, none, none,
  some w26, some w2, some w285, some w83, none, none, some w354, some w2405, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w4439, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, none,
  some w1298, some w283, none, none, some w613, some w121, some w203, some w1232, none, none, some w2815, some w771,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w7916, some w7393, some w10346, none, none, none, none, none, none,
  some w832, some w90, none, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  some w3951, none, none, none, none, some w12706, none, none, none, none, some w6840, none,
  none, none, none, some w17894, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group5_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 0, 662372242465,
  726796751905, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 0,
  39601984545, 43896951841, 0, 0, 15442793490, 18630611730, 22675038994, 27186991890, 0,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36828170085, 40854701925, 45418104677, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 1417188129, 0, 0,
  0, 0, 2839049249, 0, 0, 0, 0, 1417188114, 0,
  0, 0, 0, 2839049234, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group5_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641365535, group5_pathWords29, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords29.checked 17902641365535 = true from checked_of_cells (cells := group5_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, some w38, some w847, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w281, some w13013,
  some w1298, some w1335, none, none, some w17, some w121, some w203, some w1232, none, some w2340, some w267, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w2338, some w2392, some w1675, none, none, none, none, none, none,
  some w222, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2067, some w4754, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32373953569, 36831654945,
  39601984545, 45507433249, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36946929474, 41398265154, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40853718885, 45507420469, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309182497, 2557760289, 2843956257, 0, 0, 0, 0, 0, 0,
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

private def group5_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641365783, group5_pathWords30, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group5_pathWords30.checked 17902641365783 = true from checked_of_cells (cells := group5_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, none, some w38, some w847, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w7856, some w1216, none, none,
  some w1298, some w283, none, none, some w17, some w121, some w7855, some w1232, none, none, some w267, some w1852,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w871, some w2392, some w7430, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  some w7255, some w1703, none, none, none, none, none, none, none, none, some w11071, some w6390,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141
]
private def group5_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23160460065, 27186991905, 0, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23160460050, 27186991890, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40853718885, 45503030373, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 1447527201, 1699185441, 0,
  0, 0, 0, 0, 0, 0, 0, 1447527186, 1699185426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141
]⟩

private def group5_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641373719, group5_pathWords31, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group5_pathWords31.checked 17902641373719 = true from checked_of_cells (cells := group5_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, some w38, some w847, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w905, none, some w6597,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, none,
  some w1298, some w283, none, none, some w17, some w121, some w203, some w1232, none, none, some w267, some w1852,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w1766, some w1526, none, none, none, none,
  none, some w191, some w21, some w1692, some w2392, some w9404, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, some w631, none, some w1194, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group5_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728048497750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 40853730900, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650949, 40853718885, 45503031109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 2309165637, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group5_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641431063, group5_pathWords32, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group5_pathWords32.checked 17902641431063 = true from checked_of_cells (cells := group5_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, none, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, some w303, none, none, some w267, some w1852,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1285, some w1766, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w2425, none, none, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group5_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 0, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36827199060, 40853730900, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1702400801, 0,
  0, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group5_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641693207, group5_pathWords33, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords33.checked 17902641693207 = true from checked_of_cells (cells := group5_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w143, none, some w38, some w847, none, none,
  some w26, some w2, some w285, none, some w624, none, some w354, some w2405, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  some w4205, some w19928, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w1298, some w283, none, none, some w613, some w121, some w15, some w1035, some w5003, none, some w2815, some w771,
  none, none, none, none, none, some w755, some w3530, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1345, some w326, none, none, none, none,
  none, some w773, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w832, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, some w9117, none, none, some w11196, none, none, none, none, none, none,
  some w5490, none, none, some w6872, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group5_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508216715650, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 726675916645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  39601984545, 43896951841, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 31763544450,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 1985226801,
  0, 0, 2743559489, 0, 0, 0, 0, 0, 0,
  2023371074, 0, 0, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group5_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645297695, group5_pathWords34, 3, [0, 1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group5_pathWords34.checked 17902645297695 = true from checked_of_cells (cells := group5_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w624, none, some w354, some w2405, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  none, none, some w3006, some w13481, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w1224, some w5003, none, some w2815, some w771,
  none, none, none, some w4985, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w895, none, some w15263, some w4822, none, none, none, none,
  none, some w400, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w479, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w662,
  some w10302, some w3175, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5772, none, some w398, some w6871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9148, some w25515, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group5_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662272697620, 726697207060, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 31763544450,
  0, 39601984530, 43896951826, 0, 0, 0, 17538976163, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32373940564, 0, 39502439700, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41397917031, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221506, 0, 2557891602, 2743559442, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553419111, 2838631783,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group5_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645297743, group5_pathWords35, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group5_pathWords35.checked 17902645297743 = true from checked_of_cells (cells := group5_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, none, some w38, some w847, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, none, some w3884, some w15751, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, some w15745,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, some w483, none, none,
  some w1298, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, some w15267, some w4178, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w15262, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, some w193, some w10093, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, some w2431, some w7831,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24846, some w6878, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6866
]
private def group5_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 0, 662372241700, 726796751140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 726677071990, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 27181750833, 0, 0,
  39601984545, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 39601983780, 43896951076, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 39482304630, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 2557891617, 2843944017, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 2557890852, 2843943252, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2587369814, 2843943254, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736079497
]⟩

private def group5_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645297751, group5_pathWords36, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group5_pathWords36.checked 17902645297751 = true from checked_of_cells (cells := group5_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, none, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12596, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group5_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 0, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2475124004, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group5_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645297815, group5_pathWords37, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group5_pathWords37.checked 17902645297815 = true from checked_of_cells (cells := group5_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1345, some w2220, none, none, none, none,
  none, some w191, some w21, none, some w1577, some w6527, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w10084, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6414, some w14811,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group5_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 39479440980, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2839049761, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391524, 2839049764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group5_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645299735, group5_pathWords38, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group5_pathWords38.checked 17902645299735 = true from checked_of_cells (cells := group5_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w422, none, some w354, some w2405, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w116, some w14, none, some w1503, none,
  some w3672, some w5594, none, none, some w613, some w121, some w15, some w1224, some w3159, some w607, some w2815, some w3072,
  none, none, none, none, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w4340, none, some w4375, some w546, none, none, none, none,
  none, some w773, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  some w832, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w4374, some w13221,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8403, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group5_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18630611745, 23211909921, 0, 32373957953, 0,
  39502439745, 45502129473, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 32366810130,
  36946990098, 39601984530, 45503370258, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 45422559528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2016826386, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group5_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645301775, group5_pathWords39, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group5_pathWords39.checked 17902645301775 = true from checked_of_cells (cells := group5_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w15, none, some w254, none, some w267, some w1852,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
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
private def group5_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group5_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645301783, group5_pathWords40, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group5_pathWords40.checked 17902645301783 = true from checked_of_cells (cells := group5_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, some w38, some w847, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w6592, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1319, none, none, none,
  some w1298, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, none, none, some w1345, some w326, none, none, none, none,
  none, none, none, none, some w7389, some w2126, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w2203, none, none, none, some w193, some w4552, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, some w10025, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group5_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22657143585, 0, 0, 0,
  39601984545, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 39479440965, 43774408261, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1416069921, 0, 0,
  0, 2557891617, 2743559201, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 2468902469, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group5_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645305879, group5_pathWords41, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group5_pathWords41.checked 17902645305879 = true from checked_of_cells (cells := group5_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, some w845, some w624, none, some w354, some w2405, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w8075, some w2622, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, some w13480,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w5249, some w5003, none, some w2815, some w771,
  none, none, none, some w11267, some w2209, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w4595, some w3999, some w4623, none, none, none, none,
  none, some w773, some w86, some w958, some w4177, some w13220, none, none, none, none, none, none,
  some w832, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w5772, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, some w3515, none, none, none, none, none,
  none, none, none, none, some w8422
]
private def group5_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 0,
  662372242450, 726796751890, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662366680660, 728049481300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 726697186390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544450,
  0, 39601984530, 43896951826, 0, 0, 0, 18630125715, 23204104611, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36828182100, 40854713940, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946712421, 41392042309, 45418574149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1985221506, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 2553418838, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2468431207
]⟩

private def group5_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645330447, group5_pathWords42, 3, [1, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group5_pathWords42.checked 17902645330447 = true from checked_of_cells (cells := group5_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, none, some w624, some w473, some w354, some w3451, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w3440, some w11772, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, some w14868, some w130, some w116, some w14, none, none, some w1902,
  some w6490, some w11617, none, none, some w613, some w121, some w15, some w1224, some w5003, some w3991, some w4601, some w3859,
  none, none, none, none, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1921, some w2399, none, none, none, none,
  none, some w773, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w13073, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5772, some w12559, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10012, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group5_pathWords43 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 726778855720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10892043585, 15729124673, 18630611745, 23211909921, 0, 0, 36947060033,
  40839374145, 45503440193, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 31763544450,
  36833743890, 40860275730, 45423678482, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39584088360, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221506, 2205570066, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199995751, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group5_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645428751, group5_pathWords43, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group5_pathWords43.checked 17902645428751 = true from checked_of_cells (cells := group5_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w191, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9117, some w5214, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7265, none, some w351, none, none, none, none, none, none,
  none, none, none, some w7286
]
private def group5_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985226801,
  2205570081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199012711, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2742441000
]⟩

private def group5_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645428759, group5_pathWords44, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group5_pathWords44.checked 17902645428759 = true from checked_of_cells (cells := group5_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, some w38, some w847, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1973, none,
  some w1298, some w283, none, none, some w17, some w121, some w203, some w1232, none, none, some w267, some w1852,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w2338, some w1922, some w7985, none, none, none, none, none, none,
  some w222, some w23, some w7388, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w193, some w12706, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group5_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763630385, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390606149, 45417137989, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479440470, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557891617, 2839049249, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group5_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645559831, group5_pathWords45, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group5_pathWords45.checked 17902645559831 = true from checked_of_cells (cells := group5_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w1973, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, some w303, none, none, some w267, some w1852,
  none, none, none, none, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2025, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, some w9117, none, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w926, none, none, none, none,
  none, none, none, none, none, some w8448
]
private def group5_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763630385, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390606166, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 1985226801,
  0, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570071
]⟩

private def group5_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645821975, group5_pathWords46, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group5_pathWords46.checked 17902645821975 = true from checked_of_cells (cells := group5_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w132, none, some w2466, some w117, none, none,
  some w26, some w2, some w285, some w477, some w131, none, some w7010, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1833, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, some w116, some w14, none, none, none,
  none, some w141, none, none, none, some w121, some w15, none, none, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w656, none, none, none, none, some w1276, none, none, none, none,
  none, none, none, none, none, some w1542, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11035, none, some w9974,
  some w1106, none, none, none, none, some w3053, none, none, none, some w14500, some w1840, none,
  none, none, none, some w6879, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8386, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w7299
]
private def group5_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 508224447265, 0, 662320940065,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 508224447250, 0,
  662320940050, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 18630611745, 23211909921, 0, 0, 0,
  0, 45507564321, 0, 0, 0, 18630611730, 23211909906, 0, 0,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880980,
  0, 0, 0, 0, 45507564308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43789879141, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612853041, 0, 1215714081, 1450742561, 0, 0,
  0, 0, 2844021537, 0, 0, 0, 1215714066, 1450742546, 0,
  0, 0, 0, 2844021522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742548, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844008757
]⟩

private def group5_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649492255, group5_pathWords47, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords47.checked 17902649492255 = true from checked_of_cells (cells := group5_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w132, none, some w2466, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w80, some w141, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w85, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w3297, none, none, none, none, none, none, none, some w272,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9142, some w7299, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group5_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 508224447265, 0, 662320940065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2468644709, 2844008757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group5_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649492279, group5_pathWords48, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group5_pathWords48.checked 17902649492279 = true from checked_of_cells (cells := group5_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w132, none, none, some w117, none, none,
  some w26, some w2, some w285, none, some w131, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w188,
  some w4615, some w1750, none, none, some w613, some w121, some w15, some w258, some w1157, some w607, some w9359, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w546, none, none, none, none,
  none, some w773, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w10347, none, none, none, none, none, none, none, some w870,
  some w113, some w1796, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6045, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12704
]
private def group5_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508224447250, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36946990113,
  41396175905, 45504357153, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  36946990098, 41396175890, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 45418104950, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418158866, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2838919237
]⟩

private def group5_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649496095, group5_pathWords49, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords49.checked 17902649496095 = true from checked_of_cells (cells := group5_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, none, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w188,
  some w80, some w1750, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w85, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group5_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36946990113,
  40926266145, 45504357153, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 40926266130, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group5_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649496119, group5_pathWords50, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords50.checked 17902649496119 = true from checked_of_cells (cells := group5_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w132, none, some w2466, some w542, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w6947, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w882, some w3297, none, none, none, none, none, none, none, some w272,
  some w2984, some w1796, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3955, none, none, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9186
]
private def group5_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508224447265, 0, 662320940065,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 41395058754, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40871474535, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813281,
  0, 0, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844009319
]⟩

private def group5_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649496343, group5_pathWords51, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords51.checked 17902649496343 = true from checked_of_cells (cells := group5_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w117, none, none,
  some w26, some w2, some w136, none, some w131, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w245, some w1108, none,
  some w79, some w41, none, none, some w613, some w121, some w1412, some w258, some w1157, none, some w124, some w88,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w2339, some w6936, some w1542, none, none, none, none, none, none,
  some w1420, some w90, some w1873, some w10347, none, none, none, none, none, none, none, some w1645,
  some w113, some w795, none, none, none, none, none, none, none, none, some w1768, some w10345,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w12492, none, none, none, none, some w1843, none, none, none, none, some w17314, none,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group5_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 22657143570, 27188110098, 31764026130,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946711653, 39494911845, 43789879141, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41391573110, 45418104950, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 45418104440,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1447596833, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 1447596818, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group5_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649500191, group5_pathWords52, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords52.checked 17902649500191 = true from checked_of_cells (cells := group5_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w13, none, none,
  none, some w2, some w136, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w245, some w1108, none,
  some w80, some w1275, none, none, some w17, some w121, some w1412, some w258, some w1157, none, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w871, some w3065, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w2325, none, none, none, none, some w1843, none, none, none, none, some w4307, none,
  none, none, none, some w8466, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group5_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27188110113, 31764026145, 0,
  40926266145, 45507560225, 0, 0, 15729124674, 18630611730, 22657143570, 27188110098, 31764026130,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1450722081, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 1450722066, 0,
  0, 0, 0, 2844222514, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group5_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649500215, group5_pathWords53, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords53.checked 17902649500215 = true from checked_of_cells (cells := group5_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w117, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w245, some w1108, some w188,
  some w4615, some w1750, none, none, some w17, some w121, some w1412, some w258, some w1157, none, none, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w376,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, none, none, none, some w10096, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group5_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27188110113, 31764026145, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18630611730, 22657143570, 27188110098, 31764026130,
  0, 0, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 0,
  0, 0, 2844025633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group5_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649504279, group5_pathWords54, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group5_pathWords54.checked 17902649504279 = true from checked_of_cells (cells := group5_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w78, some w797, some w132, some w721, none, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w8758, none, none, none, none, none, none, some w5, none, some w1513, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w7507, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w7840, some w150, some w116, some w14, some w245, some w1108, some w6136,
  some w80, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, some w1199, some w85, some w204,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w2080, some w1100, none, none, none, none, none, none,
  some w222, some w23, some w1175, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w7387, some w1794,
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
private def group5_pathWords55 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371390559265, 434926880545, 508224447265, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728067286885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726674138440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186225, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36830537505,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390602309, 45507285829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921805910, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479371080, 43774338376,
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

private def group5_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649557559, group5_pathWords55, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords55.checked 17902649557559 = true from checked_of_cells (cells := group5_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w137, some w182, some w132, none, none, some w117, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w10449, some w32807, none, none, none, none, none, none, some w5, none, some w1513, some w10474,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w7507, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w7840, some w150, some w116, some w1319, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w1412, some w258, some w1157, none, none, some w456,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w7370, some w2545, some w10344, none, none, none, none, none, none,
  some w321, some w23, some w11512, some w29754, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w7387, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17605, some w8444, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25121
]
private def group5_pathWords56 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 362514326305, 434906896945, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 662249636965, 726674146405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 726674146390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726674138440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186225, 15442793505, 18630611745, 22657143585, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827199045, 41390601797, 45417133637, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390602310, 45417134150, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479371080, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2467460677, 2744676933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737267849
]⟩

private def group5_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649565719, group5_pathWords56, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords56.checked 17902649565719 = true from checked_of_cells (cells := group5_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w100, some w132, some w107, some w2466, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w1324,
  some w2023, some w141, none, none, some w17, some w121, some w15, some w258, some w1157, some w246, some w2298, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w3408, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w3297, none, none, none, none, none, none, none, some w272,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group5_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 444690813985, 508224447265, 591152960545, 662320940065,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36833743905,
  40874963745, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  36947060034, 40874963730, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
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
  0, 2742441097
]⟩

private def group5_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649623319, group5_pathWords57, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group5_pathWords57.checked 17902649623319 = true from checked_of_cells (cells := group5_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, none, some w132, some w107, none, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w188,
  some w2023, some w1750, none, none, some w17, some w121, some w15, some w258, some w1157, some w246, some w2298, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8409, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17892
]
private def group5_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 0, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36946990113,
  40874963745, 45504357153, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  36947060034, 40874963730, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2220258081, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838979912
]⟩

private def group5_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649627159, group5_pathWords58, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords58.checked 17902649627159 = true from checked_of_cells (cells := group5_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, some w107, none, some w1516, none, none,
  none, some w2, some w136, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w245, some w1108, some w1324,
  some w2023, some w13253, none, none, some w17, some w121, some w1412, some w258, some w1157, some w246, some w2298, some w13252,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w871, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w11072, none, none, none, none, some w545, none, none, none, none, some w14517, none,
  none, none, none, some w17941, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group5_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27188110113, 31764026145, 36833743905,
  40874963745, 45504426785, 0, 0, 15729124674, 18630611730, 22657143570, 27188110098, 31764026130,
  36947060034, 40874963730, 45504426770, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1447588641, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 1447588626, 0,
  0, 0, 0, 2844026674, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group5_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649631255, group5_pathWords59, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group5_pathWords59.checked 17902649631255 = true from checked_of_cells (cells := group5_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w2306, some w11667, some w132, some w107, none, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, some w1513, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w7507, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w7840, some w150, some w116, some w14, some w245, some w1108, some w1324,
  some w2023, some w1469, none, none, some w17, some w121, some w15, some w258, some w1157, some w246, some w2298, some w5876,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w2080, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w7387, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8409, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7816
]
private def group5_pathWords60 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371307676705, 435009763105, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726674138440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186225, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36833743905,
  40874963745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  36947060034, 40874963730, 45504358194, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390602309, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479371080, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2220258081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737268040
]⟩

private def group5_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649688599, group5_pathWords60, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords60.checked 17902649688599 = true from checked_of_cells (cells := group5_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, none, some w117, none, none,
  some w26, some w2, some w1300, some w83, some w131, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6448, some w1216, some w1108, none,
  some w79, some w41, none, none, some w613, some w121, some w6447, some w1232, some w1157, none, some w124, some w88,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w7916, some w1948, some w10346, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w10347, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w3951, none, none, none, none, some w7819, none, none, none, none, some w6840, none,
  none, none, none, some w9166, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7815
]
private def group5_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23207645985, 27186991905, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23207645970, 27186991890, 31764026130,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36828170085, 41391572837, 45418104677, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 45418104950, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417188129, 0, 0,
  0, 0, 2744677409, 0, 0, 0, 0, 1417188114, 0,
  0, 0, 0, 2744677394, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736867173
]⟩

private def group5_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649754143, group5_pathWords61, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords61.checked 17902649754143 = true from checked_of_cells (cells := group5_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, none, some w13, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6448, some w1216, some w1108, none,
  some w80, some w41, none, none, some w17, some w121, some w6447, some w1232, some w1157, none, some w85, some w204,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w2325, none, none, none, none, some w1944, none, none, none, none, some w4307, none,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4758
]
private def group5_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23207645985, 27186991905, 31764026145, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23207645970, 27186991890, 31764026130,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1450722081, 0, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 1450722066, 0,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735884133
]⟩

private def group5_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649754167, group5_pathWords62, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords62.checked 17902649754167 = true from checked_of_cells (cells := group5_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, none, some w208, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6448, some w1216, some w1108, some w188,
  some w1646, some w1750, none, none, some w17, some w121, some w6447, some w1232, some w1157, none, some w1621, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w2338, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w882, some w1923, none, none, none, none, none, none, none, some w272,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12704
]
private def group5_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  728118944545, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23207645985, 27186991905, 31764026145, 36946990113,
  40924177185, 45504357153, 0, 0, 15729124674, 18630611730, 23207645970, 27186991890, 31764026130,
  0, 40924177170, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2838919237
]⟩

private def group5_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649758231, group5_pathWords63, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords63.checked 17902649758231 = true from checked_of_cells (cells := group5_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch53 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, none, some w117, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w6448, some w1216, some w1108, none,
  none, none, none, none, none, none, some w6447, some w1232, some w1157, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w321, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w12492, some w9985, some w14575, none, none, none, none, none, none, none, some w17314, some w11082,
  some w24003, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, some w3378, none, none, none, none, none,
  none, none, none, none, some w17460
]
private def group6_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 23207645985, 27186991905, 31764026145, 0,
  0, 0, 0, 0, 0, 0, 23207645970, 27186991890, 31764026130,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1447596833, 1699255073, 1984467745,
  0, 0, 0, 0, 0, 0, 0, 1447596818, 1699255058,
  1984467730, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 2022904389, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022904390
]⟩

private def group6_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649762327, group6_pathWords0, 2, [0, 1, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords0.checked 17902649762327 = true from checked_of_cells (cells := group6_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w1301, some w84, some w132, none, none, some w117, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1425, none, none, none, none, none, none, some w5, some w905, some w1513, some w10474,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w7507, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w191, none, some w1692, some w2080, some w11598, none, none, none, none, none, none,
  none, some w23, some w4611, some w1949, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7387, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, some w631, some w17698, some w8444, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24556, some w7816, none, none, none, none, none, none, none, none,
  none, some w25040
]
private def group6_pathWords1 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249636950, 726674146390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726674138440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 0, 36946650949, 41390602309, 45417134149, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 41390601302, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479371080, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 2309165637, 2586912581, 2744676933, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468832584,
  2737268040, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735895689
]⟩

private def group6_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649819671, group6_pathWords1, 2, [4, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords1.checked 17902649819671 = true from checked_of_cells (cells := group6_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w107, none, some w1516, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w6448, some w1216, none, none,
  none, some w1469, none, none, none, none, some w6447, some w1232, none, none, none, some w5876,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w191, none, none, none, some w189, none, none, none, none, none, none,
  none, none, none, some w523, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w3951, some w4966, none, none, none, some w14844, none, none, none, none, some w6840, some w6842,
  none, none, none, some w8459, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group6_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 23207645985, 27186991905, 0, 0,
  0, 45423678497, 0, 0, 0, 0, 23207645970, 27186991890, 0,
  0, 0, 45504358194, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 0, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417188129, 1699246881, 0,
  0, 0, 2844029729, 0, 0, 0, 0, 1417188114, 1699246866,
  0, 0, 0, 2844029714, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group6_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649885207, group6_pathWords2, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords2.checked 17902649885207 = true from checked_of_cells (cells := group6_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1591, some w132, none, none, some w13, none, none,
  none, some w2, none, some w1590, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, some w185, some w1986, some w10473,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w15026, some w1108, none,
  some w80, some w973, none, none, some w17, some w121, some w15, some w15025, some w1157, none, some w85, some w993,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w18804, some w5857, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w7759, none, none,
  none, some w8391, none, none, none, some w1671, none, none, none, none, none, some w11084,
  none, none, none, some w9191, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group6_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 443799937825, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 726673950550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27737494305, 31764026145, 0,
  40926266145, 45507494689, 0, 0, 15729124674, 18630611730, 23211909906, 27737494290, 31764026130,
  0, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479183190, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716529, 0, 0, 0, 1702380321, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 1702380306,
  0, 0, 0, 2844218418, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group6_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902650016311, group6_pathWords3, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords3.checked 17902650016311 = true from checked_of_cells (cells := group6_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w1591, some w132, none, none, some w117, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, some w185, some w1513, some w10474,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w7507, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w7840, some w150, some w116, some w14, some w15026, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w15025, some w1157, none, none, some w456,
  none, none, none, none, some w3057, some w12855, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w2080, some w11598, none, none, none, none, none, none,
  some w222, some w23, some w15259, some w1949, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w7387, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25120
]
private def group6_pathWords4 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 443799937825, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249636950, 726674146390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726674138440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186225, 15442793505, 18630611745, 23211909921, 27737494305, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27737494290, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 23205284259, 27231816099,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390602309, 45417134149, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479379030, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479371080, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737263753
]⟩

private def group6_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902650081815, group6_pathWords4, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords4.checked 17902650081815 = true from checked_of_cells (cells := group6_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w1591, some w132, some w107, none, some w1516, none, none,
  none, some w2, none, some w1590, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, some w185, some w1986, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w15026, some w1108, some w1324,
  some w2023, some w10360, none, none, some w17, some w121, some w15, some w15025, some w1157, some w246, some w2298, some w11620,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w3408, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w7759, none, none,
  none, some w4966, none, none, none, some w545, none, none, none, none, none, some w6842,
  none, none, none, some w25706, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group6_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 443799937825, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27737494305, 31764026145, 36833743905,
  40874963745, 45504361249, 0, 0, 15729124674, 18630611730, 23211909906, 27737494290, 31764026130,
  36947060034, 40874963730, 45504361234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716529, 0, 0, 0, 1699246881, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 1699246866,
  0, 0, 0, 2844022578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group6_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902650147351, group6_pathWords5, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group6_pathWords5.checked 17902650147351 = true from checked_of_cells (cells := group6_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w1591, some w132, none, none, some w117, none, none,
  none, some w2, some w1300, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1425, none, none, none, none, none, none, some w5, some w1560, some w1986, some w10473,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w191, none, some w2338, some w896, some w5869, none, none, none, none, none, none,
  none, some w23, some w5567, some w15446, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, some w631, some w14674, some w4758, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group6_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 443799937825, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 371322364690, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249441110, 726673950550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 0, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 41390589782, 45417121622, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 2309165637, 2467448677, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group6_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902650278423, group6_pathWords6, 2, [4, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords6.checked 17902650278423 = true from checked_of_cells (cells := group6_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, some w485, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w80, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w85, some w204,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w1623, some w1356, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group6_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390605398, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group6_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902653686327, group6_pathWords7, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords7.checked 17902653686327 = true from checked_of_cells (cells := group6_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w132, none, some w2466, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w1833, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w28324, some w141, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w6947, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2077, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w1623, some w3297, none, none, none, none, none, none, none, some w272,
  some w2984, some w1389, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10004, none, none, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7297
]
private def group6_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508224447265, 0, 662320940065,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  39550682145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 41395058754, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31763109924, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390605398, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40871474535, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2022921249,
  0, 0, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843882855
]⟩

private def group6_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902653686551, group6_pathWords8, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords8.checked 17902653686551 = true from checked_of_cells (cells := group6_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w5918, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w188,
  some w4615, some w1750, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w1749,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w1623, some w7984, none, none, none, none, none, none, none, some w272,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3955, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group6_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 726674195815, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 45504357138, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390605398, 45417137238, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813281,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group6_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902653690391, group6_pathWords9, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords9.checked 17902653690391 = true from checked_of_cells (cells := group6_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w117, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w6592, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w5918, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w1412, some w258, some w1157, none, none, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w871, some w7389, some w2126, none, none, none, none, none, none,
  some w321, some w23, some w1623, some w7984, none, none, none, none, none, none, none, some w376,
  some w9350, some w29756, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, some w10025, some w7817, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959, some w3965, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group6_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 726674195815, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 39479440965, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390605398, 45417137238, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390605415, 45417137255, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 2468902469, 2737337925, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group6_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902653694487, group6_pathWords10, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group6_pathWords10.checked 17902653694487 = true from checked_of_cells (cells := group6_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, some w10384, some w845, some w131, none, some w15687, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, none, none,
  some w19804, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, none,
  none, some w1204, none, none, none, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, none, some w2209, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w239, some w86, some w958, some w4177, some w8631, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w11514, some w5861,
  none, none, none, none, none, none, none, none, none, some w9378, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w23944, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, some w1165, none, none, none, none, none,
  none, none, none, none, some w24818
]
private def group6_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371267770930, 434890119730, 508224447250, 0,
  662254802050, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272481125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  0, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23204104611, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712421, 41392042309, 45502109541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390925128, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1900583474, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2587001879
]⟩

private def group6_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901579977231, group6_pathWords11, 3, [1, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group6_pathWords11.checked 17901579977231 = true from checked_of_cells (cells := group6_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w659, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w1513, some w10474,
  none, none, none, none, none, none, none, some w6, some w1163, some w5918, none, none,
  none, none, none, none, none, none, some w1494, some w7507, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w7840, some w150, some w116, some w14, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, some w1419, some w3057, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w2080, some w11598, none, none, none, none, none, none,
  some w222, some w23, some w1623, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w7387, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w8444, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group6_pathWords12 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 726674146390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 726674195815, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726674138440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186225, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 18630216099, 23205284259, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390602309, 45417134149, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390605398, 43914830934, 0, 0,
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

private def group6_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902653751831, group6_pathWords12, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords12.checked 17902653751831 = true from checked_of_cells (cells := group6_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, none, some w117, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, some w127,
  some w7491, some w19927, none, none, none, none, none, none, some w5, none, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, some w1163, some w5918, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6448, some w1216, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w6447, some w1232, some w1157, none, none, some w456,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w2338, some w1922, some w7985, none, none, none, none, none, none,
  some w222, some w23, some w7388, some w3411, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17606, some w14752, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group6_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249686885, 726674196325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 726674195815, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23207645985, 27186991905, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23207645970, 27186991890, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390606149, 45417137989, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479440470, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2467465029, 2735900485, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group6_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902653948439, group6_pathWords13, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords13.checked 17902653948439 = true from checked_of_cells (cells := group6_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1591, some w132, none, none, some w117, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, some w185, some w1986, some w10473,
  none, none, none, none, none, none, none, some w6, some w1163, some w5918, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w1623, some w7984, none, none, none, none, none, none, none, some w286,
  some w7403, some w29755, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, some w7795, some w3647, some w8448, none, none, none, none, none, none,
  none, none, some w7799, some w2018, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group6_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 726673950550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 726674195815, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390605398, 45417137238, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390605399, 45417137239, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 2301699159, 2586911831, 2838570071,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448184,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group6_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902654210583, group6_pathWords14, 2, [5, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords14.checked 17902654210583 = true from checked_of_cells (cells := group6_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w1561, some w117, none, none,
  none, some w2, none, none, some w131, none, some w1396, some w6593, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w5359, some w7018, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w8566, some w2026,
  none, none, none, none, none, some w2167, some w15078, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w6143, some w1009, none, none, none, none,
  none, some w191, some w21, none, some w1057, some w7986, none, none, none, none, none, none,
  some w222, some w23, some w5283, some w11585, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24030, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group6_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662268372865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  662255920450, 726680429890, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662265415015, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 39485662530, 43780629826, 0, 0, 0, 0, 0, 27181287843,
  31763601555, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41391589221, 45418121061, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41391588438, 43914437718, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985249586, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group6_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902651589143, group6_pathWords15, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group6_pathWords15.checked 17902651589143 = true from checked_of_cells (cells := group6_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w847, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w188,
  some w1298, some w1750, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w267, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w882, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w1796, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3955, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9186
]
private def group6_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36946990113,
  39601984545, 45504357153, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 41398265154, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813281,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844009319
]⟩

private def group6_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902657884695, group6_pathWords16, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords16.checked 17902657884695 = true from checked_of_cells (cells := group6_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, some w38, some w847, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w245, some w1108, none,
  some w1298, some w283, none, none, some w17, some w121, some w1412, some w258, some w1157, none, some w267, some w1852,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w871, some w3065, some w7430, none, none, none, none, none, none,
  some w321, some w23, some w882, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, none, none, some w193, some w4552, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6862, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group6_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27188110113, 31764026145, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 22657143570, 27188110098, 31764026130,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 39479183205, 45503030373, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 0,
  0, 2557891617, 2743559201, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587391557, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group6_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902657888791, group6_pathWords17, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords17.checked 17902657888791 = true from checked_of_cells (cells := group6_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, none, some w132, some w107, some w38, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w1324,
  some w2023, some w1469, none, none, some w17, some w121, some w15, some w258, some w1157, some w246, some w2298, some w5876,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w3408, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, some w2737, none, none, some w545, none, none, none, none, none, none,
  some w6396, none, none, some w25532, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w10094
]
private def group6_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 0, 508224447265, 591152960545, 662372242465,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36833743905,
  40874963745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  36947060034, 40874963730, 45504358194, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 1985250081,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  1985250066, 0, 0, 2838979906, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844008759
]⟩

private def group6_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902658011671, group6_pathWords18, 3, [0, 1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group6_pathWords18.checked 17902658011671 = true from checked_of_cells (cells := group6_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w131, none, some w354, some w2405, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w245, some w1108, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w258, some w1157, none, some w2815, some w771,
  none, none, none, none, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1345, some w326, none, none, none, none,
  none, some w773, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w832, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w6831, none, none,
  none, none, some w2737, none, some w17613, none, none, none, none, none, none, none,
  some w6396, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8422
]
private def group6_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 596075841, 0, 0, 0, 0, 1985250081,
  0, 2475124033, 0, 0, 0, 0, 0, 0, 0,
  1985250066, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2468431207
]⟩

private def group6_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902662074895, group6_pathWords19, 3, [0, 1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group6_pathWords19.checked 17902662074895 = true from checked_of_cells (cells := group6_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, none, none, none, some w13, none, none,
  some w26, some w2, some w824, some w600, some w9436, none, none, some w12, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w699, none, none, some w3888, none, none, none, none, none, some w2307, none, none,
  none, none, none, none, none, none, none, none, some w2456, none, some w15690, some w32821,
  none, none, none, none, none, none, none, some w2458, none, none, none, none,
  none, none, none, none, none, none, some w2465, some w19935, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w116, none, some w15038, none, none,
  none, some w5863, none, none, none, some w121, none, some w10145, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w986, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8618, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, some w1008,
  none, some w1895, none, none, none, some w1538, none, none, none, some w2064, none, some w5209,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12517, none, none, none, some w17819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25516
]
private def group6_pathWords20 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 0, 0, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 508292641810, 0,
  0, 728121033490, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508292641300, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690809125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 662298581110, 726723090550, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 726723090040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18630611745, 0, 27792721185, 0, 0,
  0, 43914847521, 0, 0, 0, 18630611730, 0, 27256304658, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256304148, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45417126006, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 1166648097, 0, 1736786721, 0,
  0, 0, 2844082977, 0, 0, 0, 1166648082, 0, 1736786706,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703490068, 0, 0, 0, 2744668692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838762070
]⟩

private def group6_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666269359, group6_pathWords20, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords20.checked 17902666269359 = true from checked_of_cells (cells := group6_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w440, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w3270, some w275, none,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1763, some w289, none, some w85, some w204,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w406, some w1705, none, some w1554, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w8618, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, none, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group6_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 508292641825, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27256304673, 31768290081, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27793175634, 31768290066,
  0, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40926257460, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45417126006, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 0,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group6_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666269367, group6_pathWords21, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group6_pathWords21.checked 17902666269367 = true from checked_of_cells (cells := group6_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w112, none, none, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8496, some w275, none,
  some w79, some w41, none, none, some w436, some w121, some w15, some w6907, some w289, none, none, some w6523,
  none, none, none, some w9203, none, none, none, none, some w16, some w1251, none, none,
  none, none, some w156, some w406, some w1705, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, some w4371, some w19222, none, none, none, none, none, none, none, some w662,
  some w35, some w187, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, none, some w17818,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group6_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508292641060, 0, 0, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792712785, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 31768290066,
  0, 0, 43914847506, 0, 0, 0, 17739184275, 0, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41391577206, 45418109046, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 0, 2744668452, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group6_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666269271, group6_pathWords22, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group6_pathWords22.checked 17902666269271 = true from checked_of_cells (cells := group6_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w2907, none, none, some w117, none, none,
  some w26, some w2, some w285, some w477, some w2834, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w275, none,
  some w79, some w141, none, none, some w613, some w121, some w15, some w3831, some w289, none, some w124, some w142,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w986, some w8509, none, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, none, none, none, none, none, none, none, none, none,
  some w832, some w90, some w11466, some w2081, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, some w1411, none, none, none, some w4977, none, none, none, none, none, some w3052,
  none, none, none, some w6873, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group6_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 508292641345, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 508292641090, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31768290081, 0,
  40926265905, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 31768290066,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27256304148, 31768261140, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39494899830, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 1703519009, 0,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 1703518994,
  0, 0, 0, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group6_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666269471, group6_pathWords23, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords23.checked 17902666269471 = true from checked_of_cells (cells := group6_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w275, none,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, some w289, none, none, some w142,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w406, some w1705, none, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w8618, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, none, none, none, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group6_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31768290081, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45417126006, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 0, 0, 0, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group6_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666269591, group6_pathWords24, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group6_pathWords24.checked 17902666269591 = true from checked_of_cells (cells := group6_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w440, none, some w2701, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w7506, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w433, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w3270, some w275, some w1286,
  some w80, some w41, none, none, some w17, some w121, some w15, none, some w289, none, some w85, some w204,
  none, none, none, none, some w319, none, some w3659, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, some w266, some w7935, some w10363, none, none, none, none,
  none, some w191, some w21, none, some w1182, some w2989, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w8635, none, none, none, none, none, none, none, some w272,
  some w9340, some w15489, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w193, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12608, some w14781,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508292641825, 0, 662303176225,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 726674077780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085238375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27256304673, 31768290081, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 22588918179, 0,
  31713495459, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36946650708, 39479310420, 45505454388, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926057285, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45505327398, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40890471015, 45505327719, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2557891617, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555781428, 2744669732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666271287, group6_pathWords25, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group6_pathWords25.checked 17902666271287 = true from checked_of_cells (cells := group6_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1543, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w757, some w7506, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w5803, some w275, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w289, none, none, some w456,
  none, none, none, some w1994, some w319, none, some w3659, none, some w16, some w176, none, none,
  none, none, some w156, some w406, some w1705, some w266, some w7935, some w2218, none, none, none, none,
  none, some w146, some w21, none, some w4610, some w2989, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w8618, none, none, none, none, none, none, none, some w200,
  some w35, some w13194, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, some w3381, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w25238, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 507415927345, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249568340, 726674077780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 26379590193, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 18562386339, 22588918179, 0,
  31713495459, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36946650708, 39479310420, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390598021, 43914846789, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45417126006, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43914707559, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 2586912340, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2744669222, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666271383, group6_pathWords26, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords26.checked 17902666271383 = true from checked_of_cells (cells := group6_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, none, some w695, some w117, none, none,
  some w26, some w2, some w285, none, some w422, none, some w6574, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, some w309, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2806, some w275, some w188,
  some w10259, some w41, none, none, some w613, some w121, some w15, some w7318, some w289, some w607, some w28326, some w88,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w986, some w8509, none, none, some w7432, none, none, none, none,
  none, some w773, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w832, some w90, some w11466, some w2303, none, none, none, none, none, none, none, some w870,
  some w2393, some w9408, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5784, some w8460, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group6_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 0, 662338819105,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  662338819090, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 26752865313, 31768290081, 36946990113,
  39568561185, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 26752865298, 31768290066,
  36946990098, 39568561170, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27256304148, 31768261140, 0, 0, 45505458708, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39494899830, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40890405735, 45505319783, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2587251730, 2844091154, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group6_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666273311, group6_pathWords27, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords27.checked 17902666273311 = true from checked_of_cells (cells := group6_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w695, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2806, some w275, some w188,
  some w10259, some w41, none, none, some w17, some w121, some w15, none, some w289, none, some w3680, some w456,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w406, some w1705, none, some w10301, some w2550, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w2303, none, none, none, none, none, none, none, some w200,
  some w2393, some w7431, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, some w6053, none, none, some w5793,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17450, none, none, some w25711, none, none, none, none,
  none, none, none, none, none, some w11229
]
private def group6_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662338819105,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 26752865313, 31768290081, 36946990113,
  39568561185, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41396176194, 43914847554, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 41396176164, 45505458468, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40890405735, 45505188711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 2018914596, 0, 0, 2844091172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2018779446, 0, 0, 2844074294, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844074855
]⟩

private def group6_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666273431, group6_pathWords28, 3, [3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group6_pathWords28.checked 17902666273431 = true from checked_of_cells (cells := group6_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, none, some w695, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w275, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w289, none, some w3680, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w162, some w2550, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w2303, none, none, none, none, none, none, none, some w272,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w772, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12607, some w11230, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 0, 662338819105,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31768290081, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31768290066,
  0, 41396176194, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40926261540, 45505458468, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2557891361, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2555650358, 2844082742, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666273559, group6_pathWords29, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group6_pathWords29.checked 17902666273559 = true from checked_of_cells (cells := group6_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, some w695, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w7506, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2806, some w275, some w188,
  some w10259, some w41, none, none, some w17, some w121, some w15, none, some w289, none, some w3680, some w456,
  none, none, none, none, some w319, none, some w3659, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, some w266, some w7935, some w2550, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w2303, none, none, none, none, none, none, none, some w272,
  some w2393, some w13194, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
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
private def group6_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 662338819105,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 726674077780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 26752865313, 31768290081, 36946990113,
  39568561185, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41396176194, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  31713495459, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36946650708, 39479310420, 45505458468, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40890405735, 43914707559, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group6_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666275351, group6_pathWords30, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group6_pathWords30.checked 17902666275351 = true from checked_of_cells (cells := group6_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w275, some w1575,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, some w289, none, none, some w142,
  none, none, none, some w5235, none, some w4572, none, none, some w16, some w2682, none, none,
  none, none, some w156, some w406, some w1705, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w284, none, none, none, none, none, none, none, none,
  some w222, some w23, some w6498, some w1195, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w2897, some w13219,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, none, none, none, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group6_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31768290081, 36946929441,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 40926265875, 45505475091, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390602326, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 45417133656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 0, 0, 0, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group6_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666334999, group6_pathWords31, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group6_pathWords31.checked 17902666334999 = true from checked_of_cells (cells := group6_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w2002, some w440, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w3270, some w275, some w1324,
  some w80, some w2153, none, none, some w17, some w121, some w15, some w5533, some w289, some w246, some w85, some w2173,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w2679, some w3690, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, none, none, none, none, some w1538, none, none, none, some w2064, none, none,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w642
]
private def group6_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 443364693025, 508292641825, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27256304673, 31768290081, 36833743905,
  40926266145, 45505475361, 0, 0, 15729124674, 18630611730, 23211909906, 27710293314, 31768290066,
  36947060034, 40926266130, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209444
]⟩

private def group6_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666400311, group6_pathWords32, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group6_pathWords32.checked 17902666400311 = true from checked_of_cells (cells := group6_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w296, some w387, some w2907, none, none, some w117, none, none,
  some w26, some w382, some w285, some w386, some w2834, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, some w5356, some w15747,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w5355, some w15746, none, none, none, none,
  none, none, none, none, none, some w5631, none, none, none, none, none, none,
  none, none, none, none, none, some w8467, some w150, some w9210, some w202, some w6903, some w2254, none,
  some w79, some w41, none, none, some w613, some w9209, some w203, some w7325, some w2253, none, some w124, some w88,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w986, some w8509, none, none, none, none, none, none, none,
  none, some w773, some w86, some w7916, some w1948, some w10346, none, none, none, none, none, none,
  some w832, some w90, some w18808, some w11570, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w28315, some w7974,
  none, none, none, none, none, none, none, none, none, some w10319, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, some w1411, none, none, none, some w4977, none, none, none, none, none, some w3052,
  none, none, none, some w6873, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group6_pathWords33 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371390558785, 443548279585, 508292641345, 0, 0,
  702637560865, 0, 0, 251665994770, 306646197010, 371390558530, 443548279570, 508292641090, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265165910, 726689675350, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265165400, 726689674840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637996425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787771185, 15442793505, 19165385505, 22675039009, 27721765665, 31231419169, 0,
  40926265905, 45507564577, 0, 0, 15442793490, 19165385490, 22675038994, 27721765650, 31231419154,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27256304148, 31768261140, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36828170085, 41391572837, 45418104677, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39494907990, 43789875286, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494907480, 43789874776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776435593, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 1703519009, 0,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 1703518994,
  0, 0, 0, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group6_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666531359, group6_pathWords33, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords33.checked 17902666531359 = true from checked_of_cells (cells := group6_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w78, some w387, some w440, none, none, some w13, none, none,
  none, some w382, none, some w386, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, some w559, some w6227,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, some w3096, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w8467, some w150, some w9210, some w202, some w6903, some w2254, none,
  some w80, some w41, none, none, some w17, some w9209, some w203, some w7325, some w2253, none, some w85, some w204,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w23, some w13071, some w10314, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w13070, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, some w1895, none, none, none, some w1538, none, none, none, none, none, some w5209,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group6_pathWords34 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371390559265, 443548279585, 508292641825, 0, 0,
  728121033505, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 726673946710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 726673946200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787771185, 15442793505, 19165385505, 22675039009, 27721765665, 31231419169, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 19165385490, 22675038994, 27721765650, 31231419154,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479179350, 43774146646, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479178840, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 1736786721, 0,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 1736786706,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group6_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666531383, group6_pathWords34, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group6_pathWords34.checked 17902666531383 = true from checked_of_cells (cells := group6_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w872, some w387, some w59, none, some w695, some w208, none, none,
  none, some w382, none, some w386, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, some w559, some w6227,
  none, none, none, none, none, none, none, some w6, none, some w235, none, none,
  none, none, none, none, none, none, some w495, some w3096, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w8467, some w150, some w9210, some w202, some w6903, some w2254, some w188,
  some w1646, some w41, none, none, some w17, some w9209, some w203, some w7325, some w2253, none, some w1621, some w3692,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, some w2550, none, none, none, none,
  none, some w191, some w21, some w2338, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w13071, some w2303, none, none, none, none, none, none, none, some w272,
  some w18866, some w29996, none, none, none, none, none, none, none, none, some w13070, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w2017, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12607, some w11230, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords35 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 380544381985, 443548279585, 517983327265, 0, 662338819105,
  728118944545, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 726673946710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728087335495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 726673946200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787771185, 15442793505, 19165385505, 22675039009, 27721765665, 31231419169, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 19165385490, 22675038994, 27721765650, 31231419154,
  0, 40924177170, 45507434034, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 45505458468, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479179350, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40892568135, 45505458759, 0,
  0, 0, 0, 0, 0, 0, 0, 39479178840, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2587251745, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2555650358, 2844082742, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666535447, group6_pathWords35, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group6_pathWords35.checked 17902666535447 = true from checked_of_cells (cells := group6_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w3185, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1971, some w275, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w2168, some w289, none, none, some w456,
  none, none, none, some w5235, none, some w4572, none, none, some w16, some w333, none, none,
  none, none, some w156, some w10150, some w1705, some w1285, some w343, some w19126, none, none, none, none,
  none, some w191, some w21, some w284, none, none, none, none, none, none, none, none,
  some w222, some w23, some w6498, some w1949, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w2897, some w13219,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, some w23990, some w6062, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, some w1942, none, none, none, none, none, none,
  none, none, none, some w7795
]
private def group6_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 442991417905, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27741758241, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27741758226, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27741729060, 31768260900, 36827199060, 41390601812, 43914716964, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390602326, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 45417133656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 1971925284, 2301785684, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 2301699158, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301699159
]⟩

private def group6_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666859031, group6_pathWords36, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group6_pathWords36.checked 17902666859031 = true from checked_of_cells (cells := group6_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w440, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w3270, some w275, none,
  some w80, some w41, none, none, some w17, some w121, some w15, none, some w289, none, some w85, some w204,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1356, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w193, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508292641825, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27256304673, 31768290081, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2557891617, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902670463543, group6_pathWords37, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords37.checked 17902670463543 = true from checked_of_cells (cells := group6_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w275, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w289, none, none, some w456,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w406, some w1705, none, some w1345, some w2218, none, none, none, none,
  none, some w146, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w8618, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, some w4120, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 39479440980, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45417126006, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 2468902484, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902670463639, group6_pathWords38, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords38.checked 17902670463639 = true from checked_of_cells (cells := group6_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w695, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2806, some w275, some w188,
  some w10259, some w41, none, none, some w17, some w121, some w15, none, some w289, none, some w3680, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w1345, some w2550, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w2303, none, none, none, none, none, none, none, some w272,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, none, none, some w2017, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7274, some w5793,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group6_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662338819105,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 26752865313, 31768290081, 36946990113,
  39568561185, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41396176194, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 39479440980, 45505458468, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2741322377
]⟩

private def group6_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902670467607, group6_pathWords39, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group6_pathWords39.checked 17902670467607 = true from checked_of_cells (cells := group6_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1971, some w275, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w2168, some w289, none, none, some w456,
  none, none, none, none, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w156, some w10150, some w1705, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2025, some w15448, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  none, some w17371, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group6_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27741758241, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27741758226, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27741729060, 31768260900, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390606166, 45417138006, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 0, 1733858081, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group6_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902670987799, group6_pathWords40, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group6_pathWords40.checked 17902670987799 = true from checked_of_cells (cells := group6_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w2907, none, some w38, some w847, none, none,
  some w26, some w2, some w285, none, some w2834, none, some w354, some w2405, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w10144, some w275, none,
  some w1298, some w283, none, none, some w613, some w121, some w15, some w9229, some w289, none, some w2815, some w771,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w986, some w8509, none, none, none, none, none, none, none,
  none, some w773, some w86, none, none, none, none, none, none, none, none, none,
  some w832, some w90, some w11466, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, none, some w193, some w6424, none, none, none, none, none, none,
  none, none, some w398, some w12705, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group6_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508292641345, 0, 662372242465,
  726796751905, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508292641090, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27256304193, 31768290081, 0,
  39601984545, 43896951841, 0, 0, 15442793490, 18630611730, 23211909906, 27256303938, 31768290066,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27256304148, 31768261140, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39494899830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2839041042, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group6_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674657823, group6_pathWords41, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords41.checked 17902674657823 = true from checked_of_cells (cells := group6_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, some w354, some w2405, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w699, none, some w2842, some w15752, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w121, none, some w5811, none, none, some w2815, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w986, none, none, some w15268, some w3294, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2151, some w679, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, some w3052,
  none, none, some w398, some w12705, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12517, none, none, some w3132, some w25534,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515, some w3136, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group6_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  662372242450, 726796751890, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508292641300, 0, 662372241940, 726796751380, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611730, 0, 27792708690, 0,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256304148, 0, 0, 39601984020, 43896951316, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390594166, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 1703518994,
  0, 0, 2557891602, 2839041042, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703490068, 0, 0, 2557891092, 2839040532, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553418838, 2843939414, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group6_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674657935, group6_pathWords42, 2, [1, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords42.checked 17902674657935 = true from checked_of_cells (cells := group6_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w275, none,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w373, some w289, none, some w267, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31768290081, 0,
  39601984545, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31768290066,
  0, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674658071, group6_pathWords43, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group6_pathWords43.checked 17902674658071 = true from checked_of_cells (cells := group6_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1543, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w7506, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w5803, some w275, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, some w289, none, some w267, some w1852,
  none, none, none, none, some w319, none, some w3659, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, some w266, some w7935, some w2220, none, none, none, none,
  none, some w191, some w21, none, some w1577, some w6527, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w192, none, none, none, none, none, none, none, some w272,
  some w13142, some w19230, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w6424, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24849, some w25535,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 507415927345, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 726674077780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 26379590193, 31768290081, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 22588918179, 0,
  31713495459, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36946650708, 39479310420, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41398125159, 45424656999, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587383332, 2839041572, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674659863, group6_pathWords44, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords44.checked 17902674659863 = true from checked_of_cells (cells := group6_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w3185, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w26799, some w275, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, some w289, none, some w267, some w1852,
  none, none, none, some w5235, none, some w4572, none, none, some w16, some w2682, none, none,
  none, none, some w156, some w406, some w1705, some w1285, some w13144, some w29781, none, none, none, none,
  none, some w191, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w2897, some w13219,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w193, some w6424, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 442991417905, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27686963505, 31768290081, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41398265154, 45424796994, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 40926265875, 45505475091, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36827199060, 41398134564, 45424666404, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 45417133656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674723351, group6_pathWords45, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group6_pathWords45.checked 17902674723351 = true from checked_of_cells (cells := group6_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w15022, some w275, some w1324,
  some w1482, some w2153, none, none, some w17, some w121, some w15, some w5533, some w289, some w246, some w267, some w2173,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w2679, some w3690, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w2606, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5214, some w5497, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27709166625, 31768290081, 36833743905,
  40860275745, 45505475361, 0, 0, 15729124674, 18630611730, 23211909906, 27710293314, 31768290066,
  36947060034, 41398265154, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2205570081, 2555802401, 2742440993, 0, 0, 0, 0, 0, 0,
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

private def group6_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674788887, group6_pathWords46, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords46.checked 17902674788887 = true from checked_of_cells (cells := group6_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, none, some w38, some w847, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, some w559, some w6227,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w495, some w3096, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w8467, some w150, some w9210, some w202, some w6903, some w2254, none,
  some w1298, some w283, none, none, some w17, some w9209, some w203, some w7325, some w2253, none, some w267, some w1852,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w2392, some w5869, none, none, none, none, none, none,
  some w222, some w23, some w13071, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w13070, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7258, none, none, some w193, some w6424, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords47 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 726673946710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 726673946200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787771185, 15442793505, 19165385505, 22675039009, 27721765665, 31231419169, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 19165385490, 22675038994, 27721765650, 31231419154,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40853718885, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479179350, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479178840, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732608801, 0,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674919959, group6_pathWords47, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group6_pathWords47.checked 17902674919959 = true from checked_of_cells (cells := group6_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w275, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, some w289, none, some w267, some w1852,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w6424, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31768290081, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902678852119, group6_pathWords48, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords48.checked 17902678852119 = true from checked_of_cells (cells := group6_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w132, none, none, some w117, none, none,
  some w26, some w2, some w285, none, some w131, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, some w5908, some w19931, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w79, some w41, none, none, some w613, some w121, some w15, some w258, some w1157, none, some w124, some w88,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w986, some w8509, none, none, none, none, none, none, none,
  none, some w773, some w86, none, some w6936, some w1542, none, none, none, none, none, none,
  some w832, some w90, some w10290, some w19221, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, none, some w11101, none, none, some w4977, none, none, none, none, none, none,
  some w24040, none, none, some w6873, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group6_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508224447250, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 726689678695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27256304148, 31768261140, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39494911845, 43789879141, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573078, 45418104918, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 0, 1985516321,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  1985516306, 0, 0, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group6_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902683046431, group6_pathWords49, 3, [0, 1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords49.checked 17902683046431 = true from checked_of_cells (cells := group6_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1591, some w132, none, none, some w117, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, some w185, some w1986, some w10473,
  none, none, none, none, none, none, none, some w6, some w2617, some w11770, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w18804, some w5857, none, none, none, none, none, none, none, some w286,
  some w18943, some w29751, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, some w7795, some w3647, some w8448, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 726673950550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 726673950055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479183190, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390590039, 45417121879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 2301699159, 2586911831, 2838570071,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2838570072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902683570711, group6_pathWords50, 2, [5, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords50.checked 17902683570711 = true from checked_of_cells (cells := group6_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w1163, some w5918, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w1623, some w7984, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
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
private def group6_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 726674195815, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 39479440980, 43774408276, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group6_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902687240727, group6_pathWords51, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords51.checked 17902687240727 = true from checked_of_cells (cells := group6_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w847, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2617, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w267, some w1852,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w4608, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, none, some w193, some w6424, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group6_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590038, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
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

private def group6_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902691435031, group6_pathWords52, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords52.checked 17902691435031 = true from checked_of_cells (cells := group6_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w1656, none, none, some w117, none, none,
  some w26, some w2, some w285, some w477, some w9437, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7508, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w14, some w1464, some w8511, none,
  none, none, none, none, none, none, some w15, some w3831, some w27239, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w773, some w10178, none, none, none, none, none, none, none, none, none,
  some w832, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7758, none, none,
  some w1106, some w149, some w850, none, none, none, none, none, none, none, some w1840, some w312,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23927, some w10003, none, none, none, none, none,
  none, none, none, none, some w14598
]
private def group6_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 509115323425, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 509115323410, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 726689666695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 23211909921, 27792725025, 31819256865, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 27792725010, 31819256850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 31819243845, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650993, 0, 0, 1450742561, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 1737073426,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1754472773, 2022908229, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022904918
]⟩

private def group6_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699823903, group6_pathWords53, 2, [0, 1, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords53.checked 17902699823903 = true from checked_of_cells (cells := group6_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w8511, none,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, some w522, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  none, none, some w850, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5774, none, none, some w10097,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8449
]
private def group6_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31819256865, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 0, 0, 1988731681,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2019897636, 0, 0, 2844152612, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570343
]⟩

private def group6_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699824023, group6_pathWords54, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords54.checked 17902699824023 = true from checked_of_cells (cells := group6_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w1656, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w8511, none,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, some w266, some w162, some w2174, none, none, none, none,
  none, some w191, some w1974, none, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  none, none, some w850, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5774, none, none, some w10097,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25519
]
private def group6_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 509115323425, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31819256865, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 36946650708, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 0, 0, 1988731681,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2019897636, 0, 0, 2844152612, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838839911
]⟩

private def group6_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699825943, group6_pathWords55, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords55.checked 17902699825943 = true from checked_of_cells (cells := group6_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, none, none, some w117, none, none,
  some w26, some w2, some w285, none, some w422, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7508, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w14, none, some w1313, none,
  none, some w41, none, none, none, none, some w15, none, some w3159, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10178, none, none, some w8636, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7758, none, none,
  some w1106, none, some w850, none, none, some w244, none, none, none, none, some w1840, none,
  some w2427, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11109, none, none, some w17948, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group6_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 726689666695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 23211909921, 0, 32366810145, 0,
  0, 45507564577, 0, 0, 0, 0, 23211909906, 0, 32366810130,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31819243845, 0, 0, 45506306373, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650993, 0, 0, 1450742561, 0, 1988731681,
  0, 0, 2844222241, 0, 0, 0, 0, 1450742546, 0,
  1988731666, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019762501, 0, 0, 2844143941, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group6_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699827743, group6_pathWords56, 2, [0, 1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords56.checked 17902699827743 = true from checked_of_cells (cells := group6_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w5817, some w188,
  some w80, some w1334, none, none, some w17, some w121, some w15, none, some w254, none, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, some w1499, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, none, some w7834, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group6_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 31819707425, 36946990113,
  40926266145, 45506446113, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 2019902241,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 0, 2844144197, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group6_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699827767, group6_pathWords57, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords57.checked 17902699827767 = true from checked_of_cells (cells := group6_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w801, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w522, none, none, none, none, some w16, some w392, none, none,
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
  none, none, none, none, none, some w8449
]
private def group6_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2838570343
]⟩

private def group6_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699827863, group6_pathWords58, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords58.checked 17902699827863 = true from checked_of_cells (cells := group6_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w8511, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group6_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31819256865, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group6_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699827991, group6_pathWords59, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords59.checked 17902699827991 = true from checked_of_cells (cells := group6_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w422, none, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7508, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w5546, some w1067,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w3159, some w607, some w124, some w88,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1672, some w266, none, some w546, none, none, none, none,
  none, some w773, some w10178, some w3540, some w564, some w8636, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w1576, some w11599,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  some w2427, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11109, none, none, some w17890, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group6_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 726689666695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31819706900, 36946650708, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 31819243845, 36946977093, 40926126405, 45506306373, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 45418104168,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  1988731666, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019762501, 0, 0, 2838896965, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group6_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699829775, group6_pathWords60, 3, [1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group6_pathWords60.checked 17902699829775 = true from checked_of_cells (cells := group6_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, none, some w319, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, some w266, none, some w165, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, some w850, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, none, some w7834, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group6_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 36946650708, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 1988731681,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 0, 2844144197, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group6_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699829783, group6_pathWords61, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords61.checked 17902699829783 = true from checked_of_cells (cells := group6_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w254, none, none, some w456,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w165, none, none, none, none,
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
  none, none, none, none, none, some w3965
]
private def group6_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2838570087
]⟩

private def group6_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699835927, group6_pathWords62, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords62.checked 17902699835927 = true from checked_of_cells (cells := group6_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w522, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w1345, some w2218, none, none, none, none,
  none, some w146, some w1945, none, some w282, some w1603, none, none, none, none, none, none,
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
private def group6_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 39479440980, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 41390606181, 45417138021, 0, 0, 0,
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

private def group6_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704018071, group6_pathWords63, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group6_pathWords63.checked 17902704018071 = true from checked_of_cells (cells := group6_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch54 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group6_seed0, group6_seed1, group6_seed2, group6_seed3, group6_seed4, group6_seed5, group6_seed6, group6_seed7, group6_seed8, group6_seed9, group6_seed10, group6_seed11, group6_seed12, group6_seed13, group6_seed14, group6_seed15, group6_seed16, group6_seed17, group6_seed18, group6_seed19, group6_seed20, group6_seed21, group6_seed22, group6_seed23, group6_seed24, group6_seed25, group6_seed26, group6_seed27, group6_seed28, group6_seed29, group6_seed30, group6_seed31, group6_seed32, group6_seed33, group6_seed34, group6_seed35, group6_seed36, group6_seed37, group6_seed38, group6_seed39, group6_seed40, group6_seed41, group6_seed42, group6_seed43, group6_seed44, group6_seed45, group6_seed46, group6_seed47, group6_seed48, group6_seed49, group6_seed50, group6_seed51, group6_seed52, group6_seed53, group6_seed54, group6_seed55, group6_seed56, group6_seed57, group6_seed58, group6_seed59, group6_seed60, group6_seed61, group6_seed62, group6_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
