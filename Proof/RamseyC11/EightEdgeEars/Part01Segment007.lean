module
import Lean
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part01Segment006


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group50_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w499, none, some w11, none, none,
  some w26, some w2, some w285, some w600, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, some w4404,
  none, some w97, none, some w580, none, none, none, none, none, some w2997, none, some w4414,
  none, none, none, none, none, none, none, none, some w3307, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1572, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1270, none, some w124, some w88,
  none, none, none, some w522, some w767, some w277, none, none, some w16, some w176, none, none,
  none, none, some w5802, some w82, some w352, some w407, some w1116, some w920, none, none, none, none,
  none, some w146, some w5261, some w284, some w7405, some w929, none, none, none, none, none, none,
  some w159, some w5836, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w6499, none, none, none, none, none, none, none, none, none, some w6154, some w6956,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group50_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941569, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 17807411619, 22567946659, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373936724, 36946736724, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 36946650981, 41390712677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41390712167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43776104056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group50_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038623, group50_pathWords0, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group50_pathWords0.checked 17901559038623 = true from checked_of_cells (cells := group50_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w600, none, some w549, none, some w12, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w97, none, some w580, none, none, none, none, none, some w2307, none, some w4649,
  none, none, none, none, none, none, none, none, some w2456, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w2458, none, none, none, none,
  none, none, none, none, none, none, some w2465, none, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w2533, none, some w2493, none, none,
  none, some w1037, none, none, none, some w51, none, some w1845, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11037, none, some w2524,
  none, some w149, none, none, none, some w1119, none, none, none, some w6835, none, some w312,
  none, none, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12649
]
private def group50_pathWords1 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 0, 591146538610,
  0, 728121033490, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690809125, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18563504689, 0, 27153439281, 0, 0,
  0, 45507564081, 0, 0, 0, 18630613554, 0, 27793175570, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663331649, 0, 1135183649, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 1094359154, 0, 1737073426,
  0, 0, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736018038
]⟩

private def group50_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038639, group50_pathWords1, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group50_pathWords1.checked 17901559038639 = true from checked_of_cells (cells := group50_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w448, some w1644, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, none, some w1199, some w85, some w204,
  none, none, none, some w522, none, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w407, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w159, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group50_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27793175585, 32373949729, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946736724, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group50_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038647, group50_pathWords2, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group50_pathWords2.checked 17901559038647 = true from checked_of_cells (cells := group50_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, none, some w600, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w3311, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1572, some w4359,
  some w1299, some w1037, none, none, some w436, some w51, some w15, some w3274, some w1270, some w3842, some w124, some w88,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w176, none, none,
  none, none, some w5802, some w82, some w7356, some w407, some w1116, some w920, none, none, none, none,
  none, some w400, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w479, some w90, some w774, some w2903, none, none, none, none, none, none, none, some w5557,
  some w113, none, none, none, none, none, none, none, none, none, some w6154, some w114,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, none, some w312,
  none, none, none, some w1641, none, none, none, none, none, some w11081, none, none,
  none, some w17953, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group50_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591147787540, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941569, 36946736721,
  41391973697, 45507564081, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937234,
  36946663026, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373941524, 36946736724, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  1697089955, 0, 0, 0, 2844206355, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group50_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038671, group50_pathWords3, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords3.checked 17901559038671 = true from checked_of_cells (cells := group50_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w31676, none, some w11, none, none,
  some w26, some w2, some w285, some w477, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, some w4414,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w32987,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, some w281, some w1575,
  some w79, some w141, none, none, some w17, some w51, some w15, some w1035, some w851, none, some w124, some w142,
  none, none, none, none, some w767, some w277, none, none, some w16, some w93, none, none,
  none, none, some w3652, some w82, none, some w1585, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w284, some w7405, some w30032, none, none, none, none, none, none,
  some w232, some w90, some w28552, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, none, none, none, none, none, none, none, none, none, some w3851, some w114,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6835, none, some w312,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w6075,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group50_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 591150871105, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116761430, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 22567946659, 27181681059,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 36946929444, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390712677, 45507297589, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921994070, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094359154, 0, 1737073426,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2740351508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group50_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038751, group50_pathWords4, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords4.checked 17901559038751 = true from checked_of_cells (cells := group50_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w477, none, some w549, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w32982,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, none, some w1443, none, some w1688, none, none,
  none, some w141, none, none, none, some w51, none, some w1845, none, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w1276, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1195, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11037, none, some w2524,
  none, some w149, none, none, none, some w2165, none, none, none, some w6835, none, some w312,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w6075,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group50_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690813970, 0, 591146538610,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116577110, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 0, 18583488289, 0, 27173422881, 0, 0,
  0, 45507564321, 0, 0, 0, 18630613554, 0, 27793175570, 0,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507564308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663331649, 0, 1135183649, 0, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 1094359154, 0, 1737073426,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2740351508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group50_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038767, group50_pathWords5, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group50_pathWords5.checked 17901559038767 = true from checked_of_cells (cells := group50_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w477, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, none, some w1575,
  some w1299, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, some w3842, some w124, some w142,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w93, none, none,
  none, none, some w3652, some w82, some w895, some w407, some w684, some w1276, none, none, none, none,
  none, some w400, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w479, some w90, some w774, some w2903, none, none, none, none, none, none, none, some w3539,
  some w113, none, none, none, none, none, none, none, none, none, some w3851, some w114,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6835, none, some w312,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w6075,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group50_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 0, 36946929441,
  41391973697, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  36946663026, 40926265650, 45507564306, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 32373940564, 36946736724, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094359154, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2740351508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group50_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038799, group50_pathWords6, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group50_pathWords6.checked 17901559038799 = true from checked_of_cells (cells := group50_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w3559,
  none, some w6207, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5619, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6887, some w1443, some w14, some w1688, some w281, some w1575,
  some w79, some w141, none, none, some w436, some w51, some w15, some w3658, some w1413, some w3842, none, some w142,
  none, none, none, some w2742, none, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w11386, some w1585, some w162, some w1131, none, none, none, none,
  none, some w400, some w21, some w284, none, none, none, none, none, none, none, none,
  some w479, some w23, some w8582, some w2903, none, none, none, none, none, none, none, some w6138,
  some w35, none, none, none, none, none, none, none, none, none, some w6500, some w37,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, some w23360, none, some w2656,
  none, some w149, none, none, none, none, none, none, none, some w23527, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group50_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690813220,
  0, 591146608420, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729108049, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  40926265905, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373937474,
  36946663026, 0, 45507564306, 0, 0, 0, 18541414819, 0, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373952804, 36946929444, 40926261540, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390785142, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663331665, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1161468018, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group50_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038807, group50_pathWords7, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group50_pathWords7.checked 17901559038807 = true from checked_of_cells (cells := group50_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, some w1558, some w499, none, some w11, none, none,
  some w26, some w2, some w730, some w636, some w1117, some w549, none, some w50, none, none, none, some w1952,
  some w30373, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w31, some w15605, some w3436,
  none, some w1177, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, none, some w2123,
  some w79, some w41, none, none, some w14894, some w1540, some w15, some w1035, none, some w1693, some w124, some w88,
  none, none, none, some w2741, some w767, some w26608, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w5276, some w3544, some w1506, none, none, none, none,
  none, some w239, some w86, some w15228, some w5851, some w929, none, none, none, none, none, none,
  some w18500, some w90, some w774, some w943, none, none, none, none, none, none, none, some w15229,
  some w5568, none, none, none, none, none, none, none, none, none, some w28731, some w5288,
  none, none, none, none, none, none, none, none, none, some w19092, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7837
]
private def group50_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 517983061345, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 517983003970, 591146538610,
  0, 728121033010, 0, 0, 0, 297982724515, 369705322915, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 517983060325, 591147786565, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729123650, 17556871730, 23211909906, 27793174850, 0,
  36946666818, 40926265650, 45507564562, 0, 0, 0, 17740302755, 22567946659, 26107939235,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946736660, 40921929300, 45507547940, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946723173, 41391972677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373941270, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946723175, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391756920, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43792820105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205846
]⟩

private def group50_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039519, group50_pathWords8, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords8.checked 17901559039519 = true from checked_of_cells (cells := group50_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, some w3562, some w549, none, some w12, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w31, none, some w3436,
  none, some w3332, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w15651, none, none, none, none,
  none, none, none, none, none, none, some w15691, none, none, none, none, none,
  none, none, none, none, none, some w15723, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w8523, none,
  some w80, some w449, none, none, none, some w6889, some w15, some w1845, none, some w6484, some w85, some w88,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w5276, some w3544, some w5599, none, none, none, none,
  none, some w239, some w86, some w284, some w5851, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w19307, none, none, none, none, none, none, none, some w268,
  some w28762, none, none, none, none, none, none, none, none, none, some w337, some w19106,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6835, some w829, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, some w4979
]
private def group50_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 517983196690, 591146538610,
  0, 728121033490, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 728120763205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591149752615, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662303019640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701243664265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373949793, 0,
  40926266145, 45507564593, 0, 0, 0, 18162939410, 23211909906, 27793175570, 0,
  36946859538, 40926266130, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946736660, 40921929300, 45507547700, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41391972677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507294230, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41393938727, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43827729016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094359154, 1450744370, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205381
]⟩

private def group50_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039535, group50_pathWords9, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group50_pathWords9.checked 17901559039535 = true from checked_of_cells (cells := group50_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w636, none, some w549, none, some w50, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w401, some w3311, none, some w2570, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w1540, none, some w4145, none, none, none, some w88,
  none, none, none, some w2742, none, some w2885, none, none, none, some w93, none, none,
  none, none, none, some w82, none, none, none, some w9409, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2903, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w6835, none, some w312,
  none, none, none, some w1641, none, none, none, some w9962, none, some w12508, none, none,
  none, some w2166, none, none, none, none, none, some w1569, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7837
]
private def group50_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 591147787540, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 17556871730, 0, 27132598386, 0,
  0, 0, 45507564562, 0, 0, 0, 18541414819, 0, 27131349411,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507293524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1094359154, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 1093110179, 0,
  1629981091, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205846
]⟩

private def group50_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039567, group50_pathWords10, 2, [1, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group50_pathWords10.checked 17901559039567 = true from checked_of_cells (cells := group50_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, none, none, some w11, none, none,
  some w11632, some w2, none, some w661, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, some w30500, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  some w401, some w6207, none, some w667, none, none, none, none, none, some w4, none, some w5082,
  none, some w1177, none, none, none, none, none, none, some w11700, some w5619, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6887, some w139, some w14, none, some w1690, some w4359,
  some w79, some w41, none, none, some w436, some w51, some w15, some w4145, some w1413, some w1693, none, some w1132,
  none, none, none, some w2742, some w6100, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w895, some w7376, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w18734, some w1709, some w1676, none, none, none, none, none, none,
  some w479, some w13035, some w8582, some w30034, none, none, none, none, none, none, none, some w6138,
  some w5568, none, none, none, none, none, none, none, none, none, some w6500, some w5288,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, none, some w14853, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12737
]
private def group50_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 0, 0,
  728121033265, 0, 0, 251665978690, 298089816850, 0, 444690797890, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 418023704995, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  517983049300, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517983061270, 591146599030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729108049, 18630613553, 23211909921, 0, 32373941329, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937474,
  36946666818, 0, 45507563826, 0, 0, 0, 18541414819, 23104817571, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946667300, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946736661, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373940566, 36946724118, 41390785142, 45507298582, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 0, 2844206161, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205845
]⟩

private def group50_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039575, group50_pathWords11, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords11.checked 17901559039575 = true from checked_of_cells (cells := group50_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w600, none, some w549, none, some w50, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  some w8039, some w15648, none, some w580, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w6993, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w7001, none, none, none, none,
  none, none, none, none, none, none, some w7009, none, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1572, none,
  some w1299, some w1037, none, none, none, some w1540, some w15, none, some w1270, none, some w124, some w88,
  none, none, none, none, some w767, none, none, none, some w123, some w176, none, none,
  none, none, some w5802, some w82, some w352, some w8553, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w15225, some w5851, some w4387, none, none, none, none, none, none,
  some w159, some w6931, some w774, some w30036, none, none, none, none, none, none, none, some w5557,
  some w6945, none, none, none, none, none, none, none, none, none, some w6154, some w6960,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, some w1685, some w3379, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11113, some w2143, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group50_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  517983065620, 591146676820, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983065110, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941569, 0,
  41391973697, 45507564081, 0, 0, 0, 17556871730, 23211909906, 0, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373936724, 36946728468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946667301, 41391972677, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946727958, 40921928790, 45507302422, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41391833447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 2023371284, 2271552276, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371286, 2309165654, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group50_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039631, group50_pathWords12, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group50_pathWords12.checked 17901559039631 = true from checked_of_cells (cells := group50_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w7463, some w15648, none, some w8761, none, none, none, none, none, some w4, none, some w5082,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w11384, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w9276, some w1693, none, none,
  none, none, none, some w2741, some w6100, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w11444, some w15298, some w1506, none, none, none, none,
  none, some w146, some w21, some w15225, some w1709, some w4387, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w15223,
  some w5568, none, none, none, none, none, none, none, none, none, some w15325, some w5288,
  none, none, none, none, none, none, none, none, none, some w15387, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3383
]
private def group50_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517983003940, 591146676820, 0, 728120767060, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941601, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373937746,
  36946666818, 0, 0, 0, 0, 0, 17740302755, 23104817571, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946666788, 40925999700, 45507547940, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946667301, 40925999685, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946666791, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390854776, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778385801, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844221732
]⟩

private def group50_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039639, group50_pathWords13, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group50_pathWords13.checked 17901559039639 = true from checked_of_cells (cells := group50_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w477, none, some w19693, none, some w50, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  some w401, some w2774, none, some w397, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w19976,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, none, some w1575,
  some w1299, some w141, none, none, none, some w1540, some w15, none, some w851, none, some w124, some w142,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w3652, some w82, some w9277, some w5276, some w684, some w1276, none, none, none, none,
  none, some w18248, some w86, some w284, some w5851, some w4186, none, none, none, none, none, none,
  some w7894, some w90, some w18875, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, none, none, none, none, none, none, none, none, none, some w3851, some w114,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, some w1685, some w4971, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11113, some w24255, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group50_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 591150716530,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  517983049300, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116712470, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 0, 36946929441,
  41391973697, 45507564321, 0, 0, 0, 17556871730, 23211909906, 0, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 32373954068, 36946736660, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 26079697461, 32373940549, 36946650981, 41391972677, 45507547701, 0, 0, 0,
  0, 0, 0, 32373953558, 36946711638, 40921945110, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 2023371284, 2271556116, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371286, 2267239446, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group50_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039759, group50_pathWords14, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group50_pathWords14.checked 17901559039759 = true from checked_of_cells (cells := group50_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w100, some w1558, some w31673, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w7025, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w30494,
  some w6994, some w97, none, some w67, none, none, none, none, none, some w4, none, some w5082,
  none, some w1177, none, none, none, none, none, none, some w6556, none, none, some w32990,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, some w25848, none, some w1443, some w14, some w1688, some w281, some w1575,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, some w10192, some w1693, some w10274, some w142,
  none, none, none, some w2741, some w6100, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2291, some w9320, some w162, some w1506, none, none, none, none,
  none, some w18248, some w21, some w284, some w1709, some w4186, none, none, none, none, none, none,
  some w96, some w9319, some w28555, some w1195, none, none, none, none, none, none, none, some w28105,
  some w5568, none, none, none, none, none, none, none, none, none, some w28769, some w5288,
  none, none, none, none, none, none, none, none, none, some w29311, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group50_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690813985, 517983061345, 591150720865, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728120767810, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 417275159380,
  517983265060, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517983257110, 0, 0, 728116777750, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306721, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373954066,
  36946666818, 40926000450, 45507564306, 0, 0, 0, 17740302755, 23104817571, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937748, 36946927908, 40926261540, 45507547940, 0, 0, 0, 0,
  0, 26079697461, 32373936709, 36946650981, 40925999685, 45507547701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946919958, 40922010390, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946927911, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395032696, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845232521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group50_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039767, group50_pathWords15, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group50_pathWords15.checked 17901559039767 = true from checked_of_cells (cells := group50_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w634, some w499, none, some w11, none, none,
  some w26, some w2, some w285, some w636, some w793, some w549, none, some w50, none, none, none, none,
  some w609, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  some w72, some w97, none, none, none, none, none, none, none, some w31, some w6991, some w4414,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w6562, none, none, none, none,
  none, none, none, none, none, none, some w7006, none, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7845, some w1310, some w14, some w1249, none, some w1067,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, none, some w1273, some w124, some w88,
  none, none, none, some w1967, some w767, some w277, none, none, some w16, some w7434, none, none,
  none, none, some w201, some w82, some w582, some w266, some w343, some w1451, none, none, none, none,
  none, some w239, some w86, some w9312, some w1288, some w1359, none, none, none, none, none, none,
  some w7355, some w90, some w774, some w943, none, none, none, none, none, none, none, some w7926,
  some w7953, none, none, none, none, none, none, none, none, none, some w9351, some w7418,
  none, none, none, none, none, none, none, none, none, some w9375, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group50_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983069505, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 517982995810, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982995045, 591146526565, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729123905, 17825307185, 23211909921, 27793175105, 0, 36946732353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18625300899, 22567946659, 27181681059,
  0, 0, 40926265875, 45507552275, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 41390601812, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946657893, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937190, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946657895, 41390724647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390712440, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776108425, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group50_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040543, group50_pathWords16, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords16.checked 17901559040543 = true from checked_of_cells (cells := group50_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w431, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, none, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w1387, some w1199, some w85, some w204,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w343, some w1196, none, none, none, none,
  none, some w87, some w21, some w284, some w1182, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w5838,
  some w35, none, none, none, none, none, none, none, none, none, some w7958, some w37,
  none, none, none, none, none, none, none, none, none, some w7978, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group50_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983196705, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 0, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373949794,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390601812, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40926057285, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41393939064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827734409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group50_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040567, group50_pathWords17, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group50_pathWords17.checked 17901559040567 = true from checked_of_cells (cells := group50_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w8001, some w3, none, none, some w634, some w499, none, none, none, none,
  some w26, some w2, some w698, some w636, some w793, some w549, none, some w50, none, none, none, some w30189,
  some w609, some w458, none, none, none, some w8092, none, none, none, none, some w27, some w344,
  some w4026, some w3311, none, some w5382, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w6562, none, none, none, none,
  none, none, none, none, none, none, some w7006, none, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, some w8521, some w1067,
  some w1299, some w13259, none, none, some w436, some w51, some w15, some w4145, some w12945, some w1273, some w124, some w88,
  none, none, none, some w2742, some w767, some w2885, none, none, some w10270, some w93, none, none,
  none, none, some w201, some w82, some w895, some w8554, some w6502, some w1451, none, none, none, none,
  none, some w400, some w86, some w284, some w1288, some w2304, none, none, none, none, none, none,
  some w479, some w90, some w774, some w2903, none, none, none, none, none, none, none, some w28066,
  some w7953, none, none, none, none, none, none, none, none, none, some w28706, some w7418,
  none, none, none, none, none, none, none, none, none, some w29159, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group50_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 251665737025, 298089816865, 0, 0, 517983069505, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 434886056050, 517982995810, 591146538610,
  0, 728121033010, 0, 0, 0, 280618305955, 361086028195, 434884807075, 0,
  0, 0, 728116909075, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 591147787540, 0, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 32373941841, 36946732353,
  41391973697, 45507306817, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937506,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40922141715, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946732308, 41391973652, 45507552020, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 40926064965, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662951, 41390724647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390793336, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777402761, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group50_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040591, group50_pathWords18, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords18.checked 17901559040591 = true from checked_of_cells (cells := group50_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  some w2182, some w6207, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, some w5619, none, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6887, some w1310, some w14, none, some w1690, some w4359,
  some w79, some w41, none, none, some w436, some w51, some w15, some w4145, some w1413, some w3842, none, some w1132,
  none, none, none, some w2742, some w2073, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w895, some w4163, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w284, none, some w2304, none, none, none, none, none, none,
  some w479, some w3995, some w8582, some w2903, none, none, none, none, none, none, none, some w6138,
  some w4815, none, none, none, none, none, none, none, none, none, some w6500, some w4010,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w2656,
  none, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12461, none, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, some w11185
]
private def group50_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  517983000100, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 591146599030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729108049, 17825307185, 23211909921, 0, 32373941329, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937474,
  36946663026, 0, 45507563826, 0, 0, 0, 18541414819, 21783611811, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 41390785142, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390785127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1115200049, 0, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1114081699, 0,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2736088868
]⟩

private def group50_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040599, group50_pathWords19, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group50_pathWords19.checked 17901559040599 = true from checked_of_cells (cells := group50_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, some w499, none, none, none, none,
  some w26, some w2, some w698, some w600, some w793, some w549, none, some w50, none, none, none, some w476,
  some w609, some w458, none, none, none, some w3890, none, none, none, none, some w27, some w4404,
  some w72, some w97, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w4642, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w6562, none, none, none, none,
  none, none, none, none, none, none, some w7006, none, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1572, some w1067,
  some w1299, some w1037, none, none, none, some w51, some w15, none, some w1270, some w1273, some w124, some w88,
  none, none, none, some w1967, some w767, none, none, none, some w4368, some w176, none, none,
  none, none, some w5802, some w82, some w352, some w266, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w284, some w1288, some w1359, none, none, none, none, none, none,
  some w159, some w5837, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w7953, none, none, none, none, none, none, none, none, none, some w6154, some w7418,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, none, none, some w4979, none, none,
  none, none, none, none, none, none, none, some w12649
]
private def group50_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 434884807075, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 434455028500,
  517982987860, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941569, 36946732353,
  41391973697, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18625300899, 22567946659, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373936724, 36946650708, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946650981, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41390724647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736018038
]⟩

private def group50_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040655, group50_pathWords20, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords20.checked 17901559040655 = true from checked_of_cells (cells := group50_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w2905, some w8001, some w3, none, some w19449, some w634, some w499, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, some w549, none, some w50, none, none, none, none,
  some w609, some w458, none, none, none, some w8092, none, none, none, none, some w27, some w2831,
  some w2909, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w2772, some w3877, none, some w506,
  none, none, none, none, none, none, none, some w6562, none, none, none, none,
  none, none, none, none, none, none, some w7006, none, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, some w2751, some w1575,
  some w4603, some w141, none, none, none, some w51, some w15, none, some w851, some w1273, some w124, some w142,
  none, none, none, some w1967, some w767, none, none, none, some w10270, some w93, none, none,
  none, none, some w3652, some w82, some w582, some w4165, some w684, some w1451, none, none, none, none,
  none, some w239, some w86, some w284, some w1288, some w919, none, none, none, none, none, none,
  some w232, some w3843, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w7953, none, none, none, none, none, none, none, none, none, some w3851, some w7418,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12509, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group50_pathWords21 : PathTable 10 := ⟨#[
  0, 165232129345, 251665737025, 298089816865, 0, 422930167105, 517983069505, 591147787585, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 434884807075, 0,
  0, 0, 728116909075, 0, 0, 0, 0, 371390558740, 434774766100,
  517983265300, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 591150715510, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 32373954081, 36946929441,
  40926065985, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 18625300899, 22567946659, 0,
  0, 0, 40922141715, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 32373941844, 36946928148, 40926261780, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946919718, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41390724647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1652070965, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group50_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040783, group50_pathWords21, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords21.checked 17901559040783 = true from checked_of_cells (cells := group50_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, some w59, some w499, none, some w11, none, none,
  some w26, some w2, some w285, some w636, some w422, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w1503, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w254, some w607, some w124, some w88,
  none, none, none, none, some w767, some w277, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w239, some w86, some w1553, some w564, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w19310, none, none, none, none, none, none, none, some w1355,
  some w4373, none, none, none, none, none, none, none, none, none, some w1449, some w3173,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group50_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 517983327265, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 517983327250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32373957953, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373957954,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27181681059,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946997829, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507297590, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group50_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042591, group50_pathWords22, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group50_pathWords22.checked 17901559042591 = true from checked_of_cells (cells := group50_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, some w422, some w549, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w1503, none,
  some w80, some w449, none, none, none, some w51, some w15, some w1845, none, some w607, some w85, some w8643,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w239, some w86, some w284, some w564, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w13258, none, none, none, none, none, none, none, some w268,
  some w4373, none, none, none, none, none, none, none, none, none, some w337, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w9162, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group50_pathWords23 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 517983327250, 591146538610,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373957953, 0,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27793175570, 0,
  36946990098, 40926266130, 45507556370, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286070, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2741444933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group50_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042607, group50_pathWords23, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group50_pathWords23.checked 17901559042607 = true from checked_of_cells (cells := group50_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w59, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, none, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, some w1550, some w254, some w1199, some w85, some w204,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w7301, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group50_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983327265, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 0, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373957954,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844205893, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group50_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042615, group50_pathWords24, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group50_pathWords24.checked 17901559042615 = true from checked_of_cells (cells := group50_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, some w15775, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w14866, some w130, some w139, some w14, none, some w1503, some w4359,
  some w5028, some w19309, none, none, some w436, some w51, some w15, some w4145, some w3836, some w607, some w124, some w88,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w10193, some w3163, some w15293, some w546, none, none, none, none,
  none, some w400, some w86, some w10244, some w564, some w2766, none, none, none, none, none, none,
  some w479, some w90, some w774, some w2903, none, none, none, none, none, none, none, some w13041,
  some w4373, none, none, none, none, none, none, none, none, none, some w13136, some w3173,
  none, none, none, none, none, none, none, none, none, some w11583, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6835, none, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group50_pathWords25 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 728116716820, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306961, 15729124673, 18630613553, 23211909921, 0, 32373957953, 36946736721,
  40921949505, 45507294801, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373957906,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957908, 36946997780, 40921949460, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946997781, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946989351, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396015736, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43860961161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094359154, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group50_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042639, group50_pathWords25, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords25.checked 17901559042639 = true from checked_of_cells (cells := group50_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w31680, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, some w2929, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  some w2910, some w6207, none, some w667, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w5619, none, some w32989,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14866, some w6887, some w139, some w14, none, some w1690, some w188,
  some w79, some w41, none, none, some w436, some w51, some w15, some w4145, some w3836, some w3842, some w7943, some w1132,
  none, none, none, some w2742, none, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w895, some w6933, some w1225, some w165, none, none, none, none,
  none, some w400, some w21, some w10244, some w160, some w2766, none, none, none, none, none, none,
  some w479, some w23, some w28554, some w2903, none, none, none, none, none, none, none, some w13041,
  some w35, none, none, none, none, none, none, none, none, none, some w13136, some w37,
  none, none, none, none, none, none, none, none, none, some w11583, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w2656,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  none, some w2166, none, none, none, none, none, none, none, none, none, some w1051
]
private def group50_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 591151965265, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 728120890690, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  517983326500, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 0, 728116777270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306961, 15729108049, 18630613553, 23211909921, 0, 32373941329, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373957906,
  36946663026, 40926123330, 45507563826, 0, 0, 0, 18541414819, 0, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946989348, 40926253860, 45507555620, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946997781, 40926122565, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 40922009910, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946989351, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396015736, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43860961161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1115200049, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222244
]⟩

private def group50_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042647, group50_pathWords26, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group50_pathWords26.checked 17901559042647 = true from checked_of_cells (cells := group50_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, some w529, none, some w19696, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  some w2692, some w97, none, some w580, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w4647, none, some w19977,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1673, none,
  some w6150, some w1037, none, none, none, some w51, some w15, none, some w1270, some w607, some w124, some w88,
  none, none, none, none, some w767, none, none, none, some w123, some w176, none, none,
  none, none, some w5802, some w82, some w352, some w3996, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, some w284, some w564, some w897, none, none, none, none, none, none,
  some w159, some w90, some w18877, some w943, none, none, none, none, none, none, none, some w5557,
  some w4373, none, none, none, none, none, none, none, none, none, some w6154, some w3173,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, some w1685, some w3379, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, some w24257, none, none, none, none, none, none,
  none, none, none, some w17575
]
private def group50_pathWords27 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 444690801985, 0, 591151965505, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  517983326740, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 0, 728116838710, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373957921, 0,
  40926127425, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373936724, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946650981, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922071350, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 2023371284, 2271552276, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 2267365686, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309186855
]⟩

private def group50_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042703, group50_pathWords27, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group50_pathWords27.checked 17901559042703 = true from checked_of_cells (cells := group50_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w136, some w636, none, some w549, none, some w12, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, some w833, some w1176,
  none, some w7513, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, none, some w14, some w14994, none, none,
  none, some w1275, none, none, none, none, some w15, some w1845, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, none, none, some w929, none, none, none, none, none, none,
  none, none, none, some w5051, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11037, none, none,
  some w1410, some w149, none, none, none, some w2165, none, none, none, none, some w829, some w312,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w4979, none, none,
  none, none, none, none, none, none, none, some w7836
]
private def group50_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 591146538610,
  0, 728121033490, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 0, 728116696165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 0, 23211909921, 26904987425, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 23211909906, 27793175570, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 0, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663331649, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205382
]⟩

private def group50_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559046703, group50_pathWords28, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group50_pathWords28.checked 17901559046703 = true from checked_of_cells (cells := group50_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w797, none, some w721, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w8759, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, none, some w13039,
  some w80, some w1275, none, none, some w17, some w359, some w15, some w1550, none, some w1199, some w85, some w1349,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, some w1100, none, none, none, none, none, none,
  some w321, some w23, some w1175, some w7995, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w7301, none, none,
  none, none, none, none, none, none, none, some w12738
]
private def group50_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728116573285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 0, 36946863905,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507560210, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 45507285829, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40921805910, 45507285830, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844205893, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205894
]⟩

private def group50_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559046711, group50_pathWords29, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group50_pathWords29.checked 17901559046711 = true from checked_of_cells (cells := group50_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, some w499, none, none, none, none,
  some w26, some w2, some w136, some w636, none, some w19684, none, some w50, none, none, none, some w15517,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w5072, some w3311, none, some w32984, none, none, none, none, none, some w31, some w833, some w19689,
  none, some w7513, none, none, none, none, none, none, some w4200, none, none, some w19975,
  none, none, none, none, none, none, none, some w4648, none, none, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, some w9317,
  some w1299, none, none, none, some w1478, some w359, some w15, some w6455, none, some w10235, some w124, some w88,
  none, none, none, some w2742, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w407, some w6502, some w9409, none, none, none, none,
  none, some w400, some w86, some w2677, some w18965, some w929, none, none, none, none, none, none,
  some w1420, some w9314, some w28549, some w5051, none, none, none, none, none, none, none, some w1645,
  some w8583, none, none, none, none, none, none, none, none, none, some w1768, some w9380,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, none, none, none, some w12737, none, none,
  none, none, none, none, none, none, none, some w7836
]
private def group50_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 591146600050,
  0, 728121033010, 0, 0, 0, 302009256355, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049060, 591147787540, 0, 728116696420, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147787285, 0, 728116696165, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 728116696390, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 36946736705,
  41391973697, 0, 0, 0, 15729124370, 18916942610, 23211909906, 26864162930, 0,
  36946658930, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946736724, 41391973652, 45507293524, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946736709, 41391973397, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711878, 40921929030, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391576167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789928056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 0, 0, 0, 2844205845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205382
]⟩

private def group50_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559046735, group50_pathWords30, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group50_pathWords30.checked 17901559046735 = true from checked_of_cells (cells := group50_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w19589, some w31662, none, some w11, none, none,
  some w7438, some w2, some w136, some w661, some w13350, some w19684, none, some w8095, none, none, none, some w15517,
  some w13283, some w30520, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  some w5072, some w6207, none, some w667, none, none, none, none, none, some w30518, some w211, some w1176,
  none, some w13498, none, none, none, none, none, none, some w4200, some w5619, none, some w19975,
  none, none, none, none, none, none, none, some w31640, none, none, none, none,
  none, none, none, none, none, none, some w32078, none, none, none, none, none,
  none, none, none, none, none, some w32492, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w4145, none, none, none, some w8644,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w400, none, none, none, some w13263, none, none, none, none, none, none,
  none, none, none, some w30028, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, none, none, none, some w12737, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group50_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983061585, 591147787345, 0,
  728121033265, 0, 0, 251665990930, 298089816850, 362514326290, 444690797890, 517983000130, 591146600050,
  0, 728120971570, 0, 0, 0, 302009256355, 348503116195, 430858275235, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  517983049060, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0,
  430160061205, 517982987365, 591146415685, 0, 728120959765, 0, 0, 0, 0,
  0, 0, 517983049030, 591146599030, 0, 728116696390, 0, 0, 0,
  0, 0, 0, 0, 591146607655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252700280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700438554505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 27132598386, 0,
  0, 0, 45507560722, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 0, 0, 0, 45507559957, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507286342, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 0, 0, 0, 2844205845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group50_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559046743, group50_pathWords31, 2, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group50_pathWords31.checked 17901559046743 = true from checked_of_cells (cells := group50_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w30521, some w8040, some w499, none, some w5635, none, none,
  some w26, some w2, some w136, some w600, some w6992, some w549, none, some w50, none, none, none, some w476,
  some w4397, some w458, none, none, none, some w4664, none, none, none, none, some w27, some w4404,
  some w1699, some w97, none, some w580, none, none, none, none, none, some w30517, some w833, some w31635,
  none, some w7027, none, none, none, none, none, none, some w1454, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w31633, none, none, none, none,
  none, none, none, none, none, none, some w32068, none, none, none, none, none,
  none, none, none, none, none, some w32483, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w6455, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w146, none, none, none, some w9412, none, none, none, none, none, none,
  none, none, none, some w5051, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, none, none, some w25053, none, none,
  none, none, none, none, none, none, none, some w7836
]
private def group50_pathWords32 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 430880365105, 517983065665, 591147787585, 0,
  728120971825, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 370460297635, 434884807075, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 434455028500,
  517982987620, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  429826606885, 517983048805, 591146542885, 0, 728120955685, 0, 0, 0, 0,
  0, 0, 517982987590, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146542375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251655800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700421842825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 26864162930, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 45507559717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2736023333, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205382
]⟩

private def group50_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559046799, group50_pathWords32, 2, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group50_pathWords32.checked 17901559046799 = true from checked_of_cells (cells := group50_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, some w19451, none, some w13390, none, some w2624, none, none,
  some w26, some w2, some w136, some w477, some w9442, some w549, none, some w2623, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w19450, some w833, some w1176,
  none, some w11788, none, none, none, none, none, none, some w34, some w3877, none, some w13496,
  none, none, none, none, none, none, none, some w19694, none, none, none, none,
  none, none, none, none, none, none, some w19813, none, none, none, none, none,
  none, none, none, none, none, some w19880, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w340, some w14, some w1688, some w18503, some w1575,
  some w5032, some w141, none, none, some w1478, some w359, some w15, some w6455, some w851, some w18737, some w4807, some w142,
  none, none, none, none, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w3652, some w82, none, some w407, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w2677, some w15301, some w19326, none, none, none, none, none, none,
  some w1420, some w90, some w15292, some w5051, none, none, none, none, none, none, none, some w3539,
  some w18972, none, none, none, none, none, none, none, none, none, some w3851, some w19110,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7836
]
private def group50_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 430900348705, 0, 591150737185, 0,
  728120972065, 0, 0, 251665994770, 298089816850, 362514326290, 444690813970, 517983265810, 591146538610,
  0, 728120972050, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  429806623285, 517983048805, 591146415685, 0, 728120955445, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116573510, 0, 0, 0,
  0, 0, 0, 0, 591150858535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662320714360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701526779785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18916942625, 23211909921, 27173422881, 32373954113, 36946929441,
  40926204705, 45507564321, 0, 0, 15729124370, 18916942610, 23211909906, 26864162930, 32373953554,
  36946928658, 40926204690, 45507564306, 0, 0, 0, 0, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 36946736724, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946736709, 40926188085, 45507559733, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40921806150, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41395044647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43845423736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205382
]⟩

private def group50_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559046927, group50_pathWords33, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group50_pathWords33.checked 17901559046927 = true from checked_of_cells (cells := group50_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, some w13390, none, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, some w13496,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1688, some w281, some w7379,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w373, some w6922, some w28103, some w4807, some w142,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w26634, some w21, some w2677, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w23, some w15292, some w30031, none, none, none, none, none, none, none, some w28106,
  some w35, none, none, none, none, none, none, none, none, none, some w28770, some w37,
  none, none, none, none, none, none, none, none, none, some w29314, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  some w5765, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11061, none, none, none, none, some w14852,
  none, none, none, none, none, none, none, none, none, some w5512
]
private def group50_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 591150737185, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27173422881, 32373953569, 36946928673,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32373954114,
  36946921074, 40926204690, 45507564306, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 26885003829, 32373936709, 36946736709, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40921806150, 45507294534, 0, 0,
  0, 0, 0, 0, 0, 36946928679, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395044984, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845429129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 1403619105, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619108, 0, 0, 0, 0, 2844205908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205365
]⟩

private def group50_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559046935, group50_pathWords34, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords34.checked 17901559046935 = true from checked_of_cells (cells := group50_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, some w499, none, none, none, none,
  some w26, some w2, some w136, some w636, none, some w549, none, some w50, none, none, none, some w1952,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w31, some w5334, some w3436,
  none, some w32985, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, some w9317,
  some w1299, none, none, none, some w1478, some w359, some w15, some w6455, none, some w10235, some w124, some w88,
  none, none, none, some w12799, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w5276, some w3544, some w7433, none, none, none, none,
  none, some w239, some w86, some w8550, some w5851, some w929, none, none, none, none, none, none,
  some w1420, some w90, some w774, some w5051, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w829, none,
  none, none, none, some w2964, none, none, none, none, some w8383, none, none, none,
  none, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4979
]
private def group50_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 297982724515, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 517983049285, 591147786565, 0, 728116696645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 36946736705,
  41391973697, 0, 0, 0, 15729124370, 18916942610, 23211909906, 26864162930, 0,
  36946658930, 40926265650, 45507564562, 0, 0, 0, 18809850275, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946736660, 40921929300, 45507286612, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712133, 41391972677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40921928790, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1450744370, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 1416071587,
  0, 0, 0, 0, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205381
]⟩

private def group50_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559047695, group50_pathWords35, 3, [1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group50_pathWords35.checked 17901559047695 = true from checked_of_cells (cells := group50_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w1558, none, none, some w11, none, none,
  none, some w2, some w136, none, some w1117, none, none, none, none, none, none, some w1952,
  some w19382, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w4, some w5334, some w5082,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w11383, some w2123,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w9275, some w1693, none, none,
  none, none, none, some w12799, some w6100, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w2291, some w7376, some w3544, some w1506, none, none, none, none,
  none, some w87, some w21, some w8550, some w1709, some w1676, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w18727,
  some w5568, none, none, none, none, none, none, none, none, none, some w18949, some w5288,
  none, none, none, none, none, none, none, none, none, some w19079, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11186
]
private def group50_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 362407233955, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 517983049285, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 32373941345, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373937730,
  36946666818, 0, 0, 0, 0, 0, 18809850275, 23104817571, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937748, 36946667300, 40921929300, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712133, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946666535, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390850680, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778320265, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736157253
]⟩

private def group50_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559047703, group50_pathWords36, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group50_pathWords36.checked 17901559047703 = true from checked_of_cells (cells := group50_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, some w8001, some w3, some w137, none, some w634, some w499, none, none, none, none,
  some w26, some w2, some w136, some w636, some w793, some w549, none, some w50, none, none, none, none,
  some w4397, some w458, none, none, none, some w8092, none, none, none, none, some w27, none,
  some w72, some w97, none, none, none, none, none, none, none, some w31, some w1244, some w1176,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w6562, none, none, none, none,
  none, none, none, none, none, none, some w7006, none, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, some w8520, some w1067,
  some w1299, some w13259, none, none, some w1478, some w359, some w15, some w6455, some w9273, some w1273, some w124, some w88,
  none, none, none, some w1967, some w767, some w6108, none, none, some w10270, some w93, none, none,
  none, none, some w201, some w82, some w582, some w266, some w343, some w1451, none, none, none, none,
  none, some w239, some w86, some w2813, some w1288, some w1359, none, none, none, none, none, none,
  some w1420, some w90, some w774, some w5051, none, none, none, none, none, none, none, some w28060,
  some w7953, none, none, none, none, none, none, none, none, none, some w28700, some w7418,
  none, none, none, none, none, none, none, none, none, some w29151, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4979
]
private def group50_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 251665737025, 298089816865, 362514326305, 0, 517983069505, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 517982995810, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728116909075, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 591146415685, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 32373941825, 36946732353,
  41391973697, 45507306817, 0, 0, 15729124370, 18916942610, 23211909906, 26864162930, 32373937250,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18625300899, 22567946659, 26862913955,
  0, 0, 40922141715, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 41390601812, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650693, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40921928790, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946658855, 41390724647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390727800, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776354185, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205381
]⟩

private def group50_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559048719, group50_pathWords37, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords37.checked 17901559048719 = true from checked_of_cells (cells := group50_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, some w137, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, some w136, some w636, some w422, some w549, none, some w50, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, some w833, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w18000, some w130, some w340, some w14, none, some w1503, some w9317,
  some w5028, some w19308, none, none, some w1478, some w359, some w15, some w6455, some w7358, some w607, some w124, some w88,
  none, none, none, none, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w239, some w86, some w2677, some w564, some w929, none, none, none, none, none, none,
  some w1420, some w90, some w774, some w5051, none, none, none, none, none, none, none, some w15234,
  some w4373, none, none, none, none, none, none, none, none, none, some w15338, some w3173,
  none, none, none, none, none, none, none, none, none, some w15399, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9162
]
private def group50_pathWords38 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 362514326305, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 517983327250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306945, 15729124673, 18916942625, 23211909921, 0, 32373957953, 36946736705,
  40921949505, 45507294785, 0, 0, 15729124370, 18916942610, 23211909906, 26864162930, 32373957650,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946736709, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40921928790, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946985255, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395950200, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43859912585, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741444933
]⟩

private def group50_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559050767, group50_pathWords38, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group50_pathWords38.checked 17901559050767 = true from checked_of_cells (cells := group50_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17766
]
private def group50_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983327265, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735896133
]⟩

private def group50_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559050775, group50_pathWords39, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group50_pathWords39.checked 17901559050775 = true from checked_of_cells (cells := group50_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, none, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, some w6208,
  none, none, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, none, some w10238,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, none, some w1199, some w85, some w204,
  none, none, none, none, some w1741, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w87, some w21, some w3669, some w18968, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, some w631, none, none, none, none,
  none, none, none, none, none, some w2658
]
private def group50_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 0, 36946859633,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 0, 22583675299, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 41393723237, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646
]⟩

private def group50_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559071287, group50_pathWords40, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group50_pathWords40.checked 17901559071287 = true from checked_of_cells (cells := group50_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, none, some w845, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w13388, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w10434, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1572, some w9315,
  some w1299, some w1037, none, none, some w10112, some w51, some w15, none, some w1270, some w7377, some w124, some w88,
  none, none, none, some w6441, some w767, some w7319, none, none, some w123, some w176, none, none,
  none, none, some w5802, some w82, some w352, some w15226, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w13037, none, some w929, none, none, none, none, none, none,
  some w159, some w15227, some w774, some w5597, none, none, none, none, none, none, none, some w10237,
  some w113, none, none, none, none, none, none, none, none, none, some w11518, some w114,
  none, none, none, none, none, none, none, none, none, some w11576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9962, none, some w11081, none, none,
  none, some w4558, none, none, none, none, none, some w1569, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10098
]
private def group50_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591147656980, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147766870, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941569, 36946728561,
  41391973697, 45507564081, 0, 0, 15729103954, 18630613554, 23211909906, 0, 32373937234,
  36946671186, 40926265650, 45507564562, 0, 0, 0, 18557143459, 22567946659, 27147078051,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373936724, 36946670164, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946735429, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946670166, 40921928790, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946727959, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391833464, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43794044809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1093110179, 0,
  1697089955, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201558
]⟩

private def group50_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559071375, group50_pathWords41, 3, [2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group50_pathWords41.checked 17901559071375 = true from checked_of_cells (cells := group50_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w7471, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, none, some w9315,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w7377, some w1694, none,
  none, none, none, some w6441, some w1741, some w7319, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w15226, some w11513, some w8637, none, none, none, none,
  none, some w146, some w21, some w3669, none, some w1241, none, none, none, none, none, none,
  some w159, some w15227, some w1200, some w5597, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w24446, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group50_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146738980, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 0, 36946728561,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946671186, 41390925122, 0, 0, 0, 0, 18557143459, 22583675299, 27147078051,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946670164, 41390925092, 45507228244, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946670149, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936726, 36946670166, 40920884310, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309166884, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group50_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559071383, group50_pathWords42, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group50_pathWords42.checked 17901559071383 = true from checked_of_cells (cells := group50_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w6981,
  none, some w7002, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10101, none, some w1443, some w14, some w1688, some w281, some w1575,
  some w79, some w141, none, none, some w17, some w4563, some w15, some w4569, none, some w4796, some w1694, some w142,
  none, none, none, none, some w1741, some w277, none, none, some w16, some w92, none, none,
  none, none, some w10124, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w3669, none, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1195, none, none, none, none, none, none, none, some w10241,
  some w35, none, none, none, none, none, none, none, none, none, some w11524, some w37,
  none, none, none, none, none, none, none, none, none, some w11580, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w8442,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8461
]
private def group50_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  0, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9751402609, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  40926265905, 45507564321, 0, 0, 15729124674, 18583488274, 23211909906, 27173422866, 0,
  36946929426, 41390925122, 45507564306, 0, 0, 0, 0, 22583675299, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 22457905444,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919959, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394905464, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843196809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2740351268, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201814
]⟩

private def group50_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559071511, group50_pathWords43, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group50_pathWords43.checked 17901559071511 = true from checked_of_cells (cells := group50_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, none, some w1125, none, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, none, none, none, none, none,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, some w211, some w3310,
  none, some w9507, none, none, none, none, none, none, some w5, none, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w10136, none, some w8552,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, some w6930, some w1694, none,
  none, none, none, none, some w1741, some w7862, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w87, some w21, some w7927, some w6501, some w1241, none, none, none, none, none, none,
  some w321, some w23, some w1200, some w5596, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group50_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 0, 728115651685, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26880940145, 0, 36946724465,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36946671170, 41390925122, 0, 0, 0, 0, 0, 22583675299, 26878642595,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946671173, 41391584837, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40920884310, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group50_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559013911, group50_pathWords44, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group50_pathWords44.checked 17901559013911 = true from checked_of_cells (cells := group50_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, none, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w600, none, some w473, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  none, some w2459, none, some w580, none, none, none, none, none, some w2997, none, none,
  none, none, none, none, none, none, none, none, some w3307, none, none, some w13497,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1249, some w1572, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, some w1035, some w1270, some w246, some w1091, some w88,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w201, some w82, some w352, some w1388, some w5035, some w920, none, none, none, none,
  none, some w146, some w5261, none, none, some w15495, none, none, none, none, none, none,
  some w159, some w5836, some w13101, some w1003, none, none, none, none, none, none, none, some w200,
  some w6499, none, none, none, none, none, none, none, none, none, some w234, some w6956,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group50_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591152960020, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 728117625430, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175105, 32373941569, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373937234,
  36947060034, 41397146642, 45507564562, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36947060004, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 0, 0, 45507351589, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 40922858070, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776104056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group50_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559104159, group50_pathWords45, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group50_pathWords45.checked 17901559104159 = true from checked_of_cells (cells := group50_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, some w19698, none, some w32993, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, some w8521, some w1067,
  some w6146, some w30040, none, none, some w436, some w51, some w15, none, some w12945, some w3670, some w1091, some w88,
  none, none, none, some w1173, some w2073, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w5020, some w28562, some w1451, none, none, none, none,
  none, some w400, some w86, some w9326, some w5852, some w2304, none, none, none, none, none, none,
  some w479, some w90, some w761, some w3416, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w24262, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group50_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 591152947540, 0, 728117699860, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 32373941841, 36946732353,
  40922932545, 45507356241, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937506,
  36947059986, 41397146642, 45507564562, 0, 0, 0, 17488644515, 21783611811, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36947059220, 40922932500, 45507552020, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36947059221, 41397133637, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40922911830, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2268226836, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group50_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559106127, group50_pathWords46, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group50_pathWords46.checked 17901559106127 = true from checked_of_cells (cells := group50_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, some w11723, none, some w4441, none, none,
  some w26, some w2, some w698, some w600, some w793, some w473, none, some w50, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w72, some w2459, none, some w580, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w4642, none, none, some w15776,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1572, some w1586,
  some w13138, some w1037, none, none, none, some w51, some w15, none, some w1270, some w1273, some w1091, some w88,
  none, none, none, some w1173, none, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w352, some w5020, some w5035, some w920, none, none, none, none,
  none, some w146, some w86, none, some w5852, some w739, none, none, none, none, none, none,
  some w159, some w5837, some w15294, some w1003, none, none, none, none, none, none, none, some w200,
  some w7407, none, none, none, none, none, none, none, none, none, some w234, some w6513,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, some w1418
]
private def group50_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 591152948545, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987860, 591152960020, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 728117626150, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373941569, 36947060001,
  41397134657, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36946658658, 41397146642, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36947059220, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41397133637, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 40922858790, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390723687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2742440978
]⟩

private def group50_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559106191, group50_pathWords47, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group50_pathWords47.checked 17901559106191 = true from checked_of_cells (cells := group50_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, some w107, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w8093, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w3741, none, none, none, none, none, some w4, some w3561, some w7474,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, none, some w2123,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, some w10271, none,
  none, none, none, some w2741, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3985, some w9325, some w6491, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w9360, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group50_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728117634370, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 728117679700, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 591152943685, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 0, 36946724193,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 40922867010, 0, 0, 0, 0, 17740302755, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36947058980, 40922912340, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 41397129797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group50_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559107095, group50_pathWords48, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group50_pathWords48.checked 17901559107095 = true from checked_of_cells (cells := group50_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w4441, none, none,
  some w26, some w2, some w698, none, some w422, some w473, none, some w3452, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, some w2835, some w3313,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w1503, some w1067,
  some w6146, some w11625, none, none, none, some w51, some w15, none, none, some w607, some w4804, some w88,
  none, none, none, some w1173, none, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w3401, some w5020, some w1239, some w546, none, none, none, none,
  none, some w239, some w86, some w3540, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, some w4970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group50_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 591152947525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373957953, 36946732353,
  40922932545, 45507372353, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36946990098, 40923190290, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36947059220, 40922850900, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946977093, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 2271420741, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group50_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559110159, group50_pathWords49, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group50_pathWords49.checked 17901559110159 = true from checked_of_cells (cells := group50_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w529, some w8040, some w31687, none, some w5635, none, none,
  some w26, some w2, some w136, some w600, some w6992, some w473, none, some w50, none, none, none, some w476,
  some w6974, none, none, none, none, some w4664, none, none, none, none, some w27, some w109,
  some w1699, some w2459, none, some w580, none, none, none, none, none, some w31, some w833, some w31686,
  none, some w7027, none, none, none, none, none, none, some w1454, none, none, some w7024,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w340, some w14, none, some w1572, some w1586,
  some w28794, some w8645, none, none, some w1478, some w359, some w15, none, some w1270, some w11449, some w1091, some w88,
  none, none, none, none, none, none, none, none, some w7944, some w176, none, none,
  none, none, some w201, some w82, some w352, some w4599, some w5035, some w920, none, none, none, none,
  none, some w146, some w86, some w2339, some w28793, some w9412, none, none, none, none, none, none,
  some w1420, some w2759, some w9341, some w8639, none, none, none, none, none, none, none, some w1645,
  some w2896, none, none, none, none, none, none, none, none, none, some w1768, some w3292,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3137
]
private def group50_pathWords50 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690801985, 517983065665, 591152956705, 0,
  728120971825, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 591152960530,
  0, 728121033010, 0, 0, 0, 279800416675, 352529648035, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987620, 591152960020, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591152955685, 0, 728120955685, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 728117617990, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18916942625, 23211909921, 0, 32373941569, 36947060001,
  41397142817, 45507560737, 0, 0, 15729124370, 18916942610, 23211909906, 0, 32373937234,
  36947059730, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926204435, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946650468, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946711653, 41397141797, 45507559717, 0, 0, 0,
  0, 0, 0, 32373940550, 36946650438, 40922850630, 45507354950, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209445
]⟩

private def group50_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559112335, group50_pathWords50, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords50.checked 17901559112335 = true from checked_of_cells (cells := group50_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, some w107, none, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w281, some w7379,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w373, some w6922, some w246, some w4807, some w142,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6386,
  some w1410, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9100, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group50_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 591152960545, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373953569, 36946928673,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32373954114,
  36947060034, 40926204690, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308913, 1450744369, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619172, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group50_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559112471, group50_pathWords51, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group50_pathWords51.checked 17901559112471 = true from checked_of_cells (cells := group50_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, none, none, some w4441, none, none,
  some w26, some w2, some w136, none, some w793, some w473, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, some w1244, some w3313,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, some w8520, some w1067,
  some w6146, some w30039, none, none, some w1478, some w359, some w15, none, some w9273, some w11449, some w1091, some w88,
  none, none, none, some w1173, none, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w5020, some w1239, some w1451, none, none, none, none,
  none, some w239, some w86, some w2813, some w5852, some w739, none, none, none, none, none, none,
  some w1420, some w90, some w761, some w8639, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  some w1410, none, none, none, none, some w1815, none, none, none, none, some w829, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11195
]
private def group50_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 0, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 32373941825, 36946732353,
  40922932545, 45507356225, 0, 0, 15729124370, 18916942610, 23211909906, 0, 32373937250,
  36947059730, 41397146642, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36947059220, 40922850900, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650693, 41397133637, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40922911830, 45507354950, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2742427973
]⟩

private def group50_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559114255, group50_pathWords52, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group50_pathWords52.checked 17901559114255 = true from checked_of_cells (cells := group50_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w636, none, some w473, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4414,
  none, none, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, none, some w1902,
  some w418, some w41, none, none, some w17, some w51, some w15, some w1035, none, some w246, some w1091, some w88,
  none, none, none, none, some w767, some w277, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w4166, some w7405, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261
]
private def group50_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 0, 36947060033,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0,
  36947060034, 41397146642, 45507564562, 0, 0, 0, 0, 22567946659, 27181681059,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 41390712677, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166
]⟩

private def group50_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559169567, group50_pathWords53, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group50_pathWords53.checked 17901559169567 = true from checked_of_cells (cells := group50_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, none, some w473, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w1902,
  some w80, some w449, none, none, none, some w51, some w15, some w1845, none, some w1199, some w85, some w88,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w4166, some w13133, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, some w1686, none, none, none, none,
  none, none, none, none, none, some w3261
]
private def group50_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 0, 591152960530,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36947060033,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27793175570, 0,
  36946859634, 40926266130, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 41393661797, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166
]⟩

private def group50_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559169583, group50_pathWords54, 3, [1, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group50_pathWords54.checked 17901559169583 = true from checked_of_cells (cells := group50_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w473, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, some w1902,
  some w1299, none, none, none, some w436, some w51, some w15, some w4145, none, some w3670, some w1091, some w88,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w11450, some w6502, some w11624, none, none, none, none,
  none, some w400, some w86, some w4166, none, some w739, none, none, none, none, none, none,
  some w479, some w13042, some w761, some w3416, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6835, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w14667, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407
]
private def group50_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 36947060033,
  41391973697, 0, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 0,
  36947059986, 41397146642, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36947059988, 41391973652, 45507354964, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36947042629, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940566, 36947042646, 40922911830, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094359154, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309190164, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494
]⟩

private def group50_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559169615, group50_pathWords55, 3, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group50_pathWords55.checked 17901559169615 = true from checked_of_cells (cells := group50_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  none, some w3717, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5619, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6887, some w139, some w14, none, some w1690, some w28122,
  some w418, some w41, none, none, some w436, some w51, some w15, some w4145, some w1413, some w3670, none, some w1132,
  none, none, none, some w2742, none, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w895, some w28121, some w6949, some w1131, none, none, none, none,
  none, some w400, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w479, some w13042, some w181, some w3416, none, none, none, none, none, none, none, some w6138,
  some w35, none, none, none, none, none, none, none, none, none, some w6500, some w37,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w2656,
  none, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  none, some w2166, none, none, none, none, none, none, none, none, none, some w642
]
private def group50_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  0, 591152959780, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729108049, 18630613553, 23211909921, 0, 32373941329, 36947043409,
  41397146657, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937474,
  36947059986, 0, 45507563826, 0, 0, 0, 18541414819, 0, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36947042644, 41397145892, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373940566, 36947042646, 40922850390, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1115200049, 0, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209444
]⟩

private def group50_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559169623, group50_pathWords56, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group50_pathWords56.checked 17901559169623 = true from checked_of_cells (cells := group50_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, none, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group50_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 0, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group50_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559177751, group50_pathWords57, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group50_pathWords57.checked 17901559177751 = true from checked_of_cells (cells := group50_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w19692, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, some w1113, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, none, some w19981,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, none, some w139, none, some w448, none, none,
  none, some w41, none, none, none, some w51, none, some w692, none, none, none, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, none, some w2175, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w19317, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, some w2110,
  none, some w149, none, none, none, some w1944, none, none, none, some w3375, none, some w312,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12741
]
private def group50_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591149884705, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 728118792790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 0, 18630613553, 0, 27793175585, 0, 0,
  0, 45507564577, 0, 0, 0, 18630613554, 0, 27186993714, 0,
  0, 0, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507564084, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507424854, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844214049, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213846
]⟩

private def group50_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559235255, group50_pathWords58, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group50_pathWords58.checked 17901559235255 = true from checked_of_cells (cells := group50_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w31653, none, some w11, none, none,
  none, some w2, none, some w83, none, some w31641, none, none, none, none, none, some w1026,
  none, some w30527, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w11719, none, some w667, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w11718, none, some w32997,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14860, none, some w139, some w202, some w2075, some w1690, none,
  some w79, some w41, none, none, some w14891, some w51, some w203, some w692, some w1413, none, some w28707, some w15501,
  none, none, none, none, some w26334, none, none, none, some w16, some w15500, none, none,
  none, none, some w73, some w22, some w895, some w28068, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w1066, some w896, some w30049, none, none, none, none, none, none,
  some w479, some w23, some w28572, some w30048, none, none, none, none, none, none, none, some w18728,
  some w35, none, none, none, none, none, none, none, none, none, some w18957, some w37,
  none, none, none, none, none, none, none, none, none, some w19089, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w17780,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17779
]
private def group50_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591147595345, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146608450,
  0, 0, 0, 0, 0, 283826948515, 0, 434098375075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 591147390580, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591147390070, 0, 728118735190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004369, 0, 18630613553, 22675039009, 27186993713, 32373941329, 0,
  40926265905, 45507564577, 0, 0, 15729116434, 18630613554, 22675038994, 27186993714, 32373937474,
  0, 41390794562, 45507432754, 0, 0, 0, 0, 21781514659, 0,
  0, 0, 40926265875, 45507432739, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946663028, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946724709, 41390589797, 45507420949, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 40923967830, 45507420502, 0, 0,
  0, 0, 0, 0, 0, 36946711879, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576184, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789928329, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2736871028, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736870518
]⟩

private def group50_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559235159, group50_pathWords59, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group50_pathWords59.checked 17901559235159 = true from checked_of_cells (cells := group50_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w26250, some w202, some w1972, some w281, none,
  some w4372, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w2340, none, some w1348,
  none, none, none, some w522, none, some w8486, none, none, some w16, some w6188, none, none,
  none, none, some w73, some w22, some w352, some w7378, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w1066, some w896, some w1675, none, none, none, none, none, none,
  some w159, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w5275,
  some w35, none, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w6869, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12741
]
private def group50_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 19203241249, 22675039009, 27793175841, 32373953569, 0,
  41395057697, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946929474, 0, 45507433234, 0, 0, 0, 17807411619, 0, 27150223779,
  0, 0, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946728564, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2740352033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213846
]⟩

private def group50_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559235479, group50_pathWords60, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group50_pathWords60.checked 17901559235479 = true from checked_of_cells (cells := group50_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, some w634, none, none, some w11, none, none,
  some w26, some w2, some w285, some w83, some w793, none, none, some w50, none, none, none, none,
  some w8007, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w6991, some w252,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7845, some w1310, some w202, some w6106, none, some w1067,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, some w1273, some w124, some w88,
  none, none, none, some w1173, some w3056, some w8483, none, none, some w16, some w7434, none, none,
  none, none, some w201, some w82, some w582, some w266, none, some w1451, none, none, none, none,
  none, some w239, some w86, some w4358, some w1288, some w1359, none, none, none, none, none, none,
  some w7355, some w90, none, some w9411, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group50_pathWords61 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 517983069505, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 369925523875, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982995045, 591146411845, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729123905, 17825307185, 22675039009, 26381687345, 0, 36946732353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 23123691939, 26328140195,
  0, 0, 40926265875, 45507552275, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 0, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946732869, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937190, 36946711638, 0, 45507416870, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group50_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559237151, group50_pathWords61, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group50_pathWords61.checked 17901559237151 = true from checked_of_cells (cells := group50_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, none, some w84, none, some w31658, none, some w4867, none, none,
  none, some w2, none, some w83, none, some w31639, none, none, none, none, none, some w1360,
  none, some w30502, none, none, none, some w741, none, none, none, none, some w4189, some w344,
  some w72, some w11719, none, some w5382, none, none, none, none, none, some w3705, none, some w252,
  none, none, none, none, none, none, none, none, none, some w11718, none, some w33000,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w14860, none, some w139, some w202, some w2075, some w8521, none,
  some w6147, some w4831, none, none, some w14891, some w51, some w203, some w692, some w12945, none, some w28705, some w15501,
  none, none, none, none, some w2073, none, none, none, some w2895, some w15500, none, none,
  none, none, some w26333, some w11334, some w895, some w266, some w11484, some w15505, none, none, none, none,
  none, some w400, some w3984, some w4358, some w3679, some w2304, none, none, none, none, none, none,
  some w479, some w28065, some w28577, some w30052, none, none, none, none, none, none, none, some w18728,
  some w2024, none, none, none, none, none, none, none, none, none, some w18957, some w1769,
  none, none, none, none, none, none, none, none, none, some w19089, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17343, none, none, none, some w17780,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17779
]
private def group50_pathWords62 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 0, 434991899425, 0, 591147725905, 0,
  728118944305, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146600290,
  0, 0, 0, 0, 0, 296661518755, 0, 421263804835, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 444690800980,
  517982987860, 591147390580, 0, 728120832340, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591147390070, 0, 728118924070, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004369, 0, 18630613553, 22675039009, 27186993713, 32373941841, 0,
  40924176945, 45507434017, 0, 0, 15729116434, 18630613554, 22675038994, 27186993714, 32373937506,
  0, 41390786402, 45507432754, 0, 0, 0, 0, 21783611811, 0,
  0, 0, 40924176915, 45507432739, 0, 0, 0, 0, 21780666484,
  27793174868, 32373940564, 36946650708, 40926064980, 45507551572, 0, 0, 0, 0,
  0, 27793175061, 32373936741, 36946732869, 41390597957, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662518, 40924156710, 45507432742, 0, 0,
  0, 0, 0, 0, 0, 36946711879, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576184, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789928329, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1648007284, 0, 0, 0, 2736871028, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736870518
]⟩

private def group50_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559237191, group50_pathWords62, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group50_pathWords62.checked 17901559237191 = true from checked_of_cells (cells := group50_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group50_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, none, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w4032, none, none, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w4201, none, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w1310, some w202, some w6106, none, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, none, none,
  none, none, none, some w1994, some w3056, some w8486, none, none, some w16, some w6188, none, none,
  none, none, some w73, some w22, some w352, some w266, some w7401, none, none, none, none, none,
  none, some w146, some w21, some w4358, some w3679, none, none, none, none, none, none, none,
  some w159, some w23, some w8581, none, none, none, none, none, none, none, none, some w5275,
  some w2024, none, none, none, none, none, none, none, none, none, some w5281, some w1769,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  some w4962, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8381, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group50_pathWords63 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146407540, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 17825307185, 22675039009, 26381687345, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 0, 0, 0, 0, 18562386339, 23123691939, 27150223779,
  0, 0, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650708, 41390593652, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946732869, 41390597957, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390593142, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 1417189937, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1379571828, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group50_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559237271, group50_pathWords63, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group50_pathWords63.checked 17901559237271 = true from checked_of_cells (cells := group50_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch2 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group50_seed0, group50_seed1, group50_seed2, group50_seed3, group50_seed4, group50_seed5, group50_seed6, group50_seed7, group50_seed8, group50_seed9, group50_seed10, group50_seed11, group50_seed12, group50_seed13, group50_seed14, group50_seed15, group50_seed16, group50_seed17, group50_seed18, group50_seed19, group50_seed20, group50_seed21, group50_seed22, group50_seed23, group50_seed24, group50_seed25, group50_seed26, group50_seed27, group50_seed28, group50_seed29, group50_seed30, group50_seed31, group50_seed32, group50_seed33, group50_seed34, group50_seed35, group50_seed36, group50_seed37, group50_seed38, group50_seed39, group50_seed40, group50_seed41, group50_seed42, group50_seed43, group50_seed44, group50_seed45, group50_seed46, group50_seed47, group50_seed48, group50_seed49, group50_seed50, group50_seed51, group50_seed52, group50_seed53, group50_seed54, group50_seed55, group50_seed56, group50_seed57, group50_seed58, group50_seed59, group50_seed60, group50_seed61, group50_seed62, group50_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group51_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, some w1558, none, none, some w11, none, none,
  some w8662, some w2, some w11646, some w83, some w1117, none, none, some w9508, none, none, none, none,
  some w13295, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w3561, some w5620,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w5083, none, none, none, none,
  none, none, none, none, none, none, some w5357, none, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18072, some w1310, some w202, some w6106, none, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, some w1693, some w13104, some w11627,
  none, none, none, some w2741, some w3056, some w18247, none, none, some w16, some w19316, none, none,
  none, none, some w73, some w22, some w3985, some w1109, none, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, some w15499, none, none, none, none, none, none, none, some w18726,
  some w7955, none, none, none, none, none, none, none, none, none, some w18948, some w8603,
  none, none, none, none, none, none, none, none, none, some w19078, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group51_pathWords0 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 517983061345, 0, 0,
  728121033265, 0, 0, 251665864210, 298089816850, 369697064770, 434991899410, 517983003970, 0,
  0, 728118944050, 0, 0, 0, 0, 369673865635, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 591147394885, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729115745, 17825307185, 22675039009, 26381687345, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946666818, 40924176690, 45507434002, 0, 0, 0, 17740302755, 23123691939, 26076481955,
  0, 0, 40926265875, 45507421715, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946712148, 0, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45507420950, 0, 0,
  0, 0, 0, 0, 0, 36946666055, 41391580487, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390843000, 43789997176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778197385, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group51_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559238167, group51_pathWords0, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group51_pathWords0.checked 17901559238167 = true from checked_of_cells (cells := group51_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, none, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w3389, some w1503, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w5529, some w254, some w607, some w1621, some w88,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2601, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, some w1923, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7815
]
private def group51_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 0, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 26752873505, 32373957953, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 26752873490, 32373957954,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736867173
]⟩

private def group51_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559239199, group51_pathWords1, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group51_pathWords1.checked 17901559239199 = true from checked_of_cells (cells := group51_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w31682, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, some w801, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, some w4201, none, some w33001,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w3389, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w146, none, none, none, some w897, none, none, none, none, none, none,
  none, none, none, some w1923, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  some w4962, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8381, some w472, none, none, none, some w1051,
  none, none, none, none, none, some w1787, none, none, none, some w4326, none, none,
  none, none, none, none, none, none, none, some w6881
]
private def group51_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591151973665, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 728118927670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 26752873505, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 45507555621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 1417189937, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1379571828, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844222245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213814
]⟩

private def group51_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559239319, group51_pathWords2, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group51_pathWords2.checked 17901559239319 = true from checked_of_cells (cells := group51_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w1189, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w3389, some w281, some w188,
  some w1646, some w1335, none, none, some w17, some w51, some w203, some w692, some w254, some w2340, some w1621, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1066, some w160, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w1923, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4962, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, none, none, none, some w8464, none, none,
  none, none, none, none, none, none, none, some w6881
]
private def group51_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591150871585, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 26752873505, 32373953569, 36946990113,
  40924177185, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36946929474, 40924177170, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40926122565, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417189937, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 0, 0, 0, 2844213813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213814
]⟩

private def group51_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559239447, group51_pathWords3, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group51_pathWords3.checked 17901559239447 = true from checked_of_cells (cells := group51_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells4 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10060
]
private def group51_pathWords4 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735892293
]⟩

private def group51_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559241231, group51_pathWords4, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group51_pathWords4.checked 17901559241231 = true from checked_of_cells (cells := group51_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, none, none, some w13, none, none,
  none, some w2, some w1361, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, none, none,
  some w80, some w1275, none, none, some w17, some w359, some w203, some w2386, none, none, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w896, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w4962, some w149, none, none, none, none, none, none, none, none, some w2380, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group51_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 0, 0,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417189937, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group51_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559243319, group51_pathWords5, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group51_pathWords5.checked 17901559243319 = true from checked_of_cells (cells := group51_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w30086, some w1, some w3, some w1362, some w84, none, none, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w4032, none, none, none, none, none, none, none, some w30526, some w211, some w127,
  none, none, none, none, none, none, none, none, some w1454, some w4201, none, none,
  none, none, none, none, none, none, none, some w31629, none, none, none, none,
  none, none, none, none, none, none, some w32050, none, none, none, none, none,
  none, none, none, none, none, some w32439, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, some w352, some w4599, none, none, none, none, none, none,
  none, some w146, some w21, some w871, none, none, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w5275,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8381, some w472, some w515, some w2661, none, none,
  none, none, none, none, none, some w1787, some w2282, some w631, none, none, none, none,
  none, none, none, none, some w4968, some w4974, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group51_pathWords6 : PathTable 10 := ⟨#[
  0, 160599415345, 251665994785, 298089816865, 370567389985, 434991899425, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 591146407540, 0, 0, 0, 0, 0, 0, 0,
  431520100645, 517982987365, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 591146407030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249497720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387313545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650468, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650213, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1379571828, 1737073444, 2023371044, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 2023371045, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334, 2309165638, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639
]⟩

private def group51_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559243415, group51_pathWords6, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group51_pathWords6.checked 17901559243415 = true from checked_of_cells (cells := group51_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w3873, some w1189, none, some w2624, none, none,
  none, some w2, some w1361, some w83, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, some w127,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w281, some w7379,
  some w5032, some w1335, none, none, some w17, some w359, some w203, some w2386, some w6922, some w2340, some w4807, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w871, some w5031, some w1675, none, none, none, none, none, none,
  some w321, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w4962, none, none, none, none, some w1843, none, none, none, none, some w2380, none,
  none, none, none, some w17960, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8464
]
private def group51_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 517983265825, 591150871585, 0,
  728120972065, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 32373953569, 36946928673,
  40926204705, 45507433249, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 32373954114,
  36946929474, 40926204690, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926191925, 45507420469, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417189937, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844214578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844213813
]⟩

private def group51_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559243543, group51_pathWords7, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group51_pathWords7.checked 17901559243543 = true from checked_of_cells (cells := group51_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w1362, some w84, some w634, none, none, some w4867, none, none,
  some w26, some w2, some w1361, some w83, some w793, none, none, some w50, none, none, none, none,
  some w8007, none, none, none, none, some w741, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w1244, some w252,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w11244, some w14892, some w340, some w202, some w2387, some w8520, some w1067,
  some w6147, some w4831, none, none, some w1478, some w359, some w203, some w2386, some w9273, some w1273, some w124, some w88,
  none, none, none, some w1173, none, some w8483, none, none, some w2895, some w15502, none, none,
  none, none, some w201, some w82, some w582, some w266, none, some w1451, none, none, none, none,
  none, some w239, some w86, some w2813, some w1288, some w1359, none, none, none, none, none, none,
  some w1420, some w90, none, some w9411, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10060
]
private def group51_pathWords8 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 370567389985, 434991899425, 517983069505, 0, 0,
  728118944305, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 369925523875, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 591146411845, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10275559985, 15729116705, 18916942625, 22675039009, 26970006305, 32373941825, 36946732353,
  40924176945, 45507434017, 0, 0, 15729124370, 18916942610, 22675038994, 26970006290, 32373937250,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 26328140195,
  0, 0, 40924176915, 45507437075, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 0, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650693, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 45507416870, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735892293
]⟩

private def group51_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559245327, group51_pathWords8, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group51_pathWords8.checked 17901559245327 = true from checked_of_cells (cells := group51_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w59, none, none, some w208, none, none,
  none, some w2, some w1361, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w2211, some w188,
  some w1646, some w19320, none, none, some w17, some w359, some w203, some w2386, some w254, none, some w1621, some w19319,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, some w1923, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w4962, none, none, none, none, some w244, none, none, none, none, some w2380, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4758
]
private def group51_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 517983327265, 0, 0,
  728118944545, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 32373957665, 36946990113,
  40924177185, 45507437345, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 32373957954,
  0, 40924177170, 45507437330, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417189937, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735884133
]⟩

private def group51_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559247383, group51_pathWords9, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords9.checked 17901559247383 = true from checked_of_cells (cells := group51_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w83, none, some w549, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, none,
  some w80, some w449, none, none, none, some w51, some w203, some w1845, none, some w1199, some w85, some w88,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w1692, some w13133, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, some w312,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, some w1686, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group51_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434991899410, 0, 591146538610,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 0,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 22675038994, 27793175570, 0,
  36946859634, 40926266130, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 41393661797, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group51_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559300655, group51_pathWords10, 3, [1, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group51_pathWords10.checked 17901559300655 = true from checked_of_cells (cells := group51_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w499, none, none, none, none,
  some w26, some w2, none, some w83, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w31659, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w14860, none, some w139, none, some w2075, none, some w28089,
  none, none, none, none, none, some w51, none, some w692, none, some w28064, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w407, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7756, none, some w2110,
  none, some w149, none, some w14665, none, none, none, none, none, some w3375, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w6858, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407
]
private def group51_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147778390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004369, 0, 18630613553, 0, 27186993713, 0, 36946736209,
  0, 0, 0, 0, 0, 18630613554, 0, 27186993714, 0,
  36946662514, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36946736724, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312769, 0, 1200202529, 0, 1737073441, 0,
  2309171009, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309169492, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494
]⟩

private def group51_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559300687, group51_pathWords11, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group51_pathWords11.checked 17901559300687 = true from checked_of_cells (cells := group51_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w499, none, none, none, none,
  some w26, some w2, none, some w83, none, some w6564, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w905, none, some w11785,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w202, some w1688, none, some w8555,
  some w1299, some w1335, none, none, none, some w51, some w203, some w692, some w851, none, some w11525, some w1348,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w3652, some w82, none, some w407, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w1692, some w1948, some w11626, none, none, none, none, none, none,
  some w232, some w90, some w13103, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, none, none, none, none, none, none, none, none, none, some w3851, some w114,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3375, none, some w312,
  none, none, none, some w10069, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w6075,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group51_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591150871570,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728118666070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 22675039009, 27173422881, 0, 36946921249,
  41391973697, 45507433249, 0, 0, 0, 18630613554, 22675038994, 27186993714, 32373953554,
  0, 41395057682, 45507433234, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 36946736724, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 41391572837, 45507416629, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40923898710, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 2740352018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2740351508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group51_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559300879, group51_pathWords12, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group51_pathWords12.checked 17901559300879 = true from checked_of_cells (cells := group51_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w84, some w1558, some w19688, none, some w11, none, none,
  some w8662, some w2, some w11646, some w83, some w1117, some w15647, none, some w9508, none, none, none, some w1952,
  some w13295, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w4, none, some w5082,
  none, some w1177, none, none, none, none, none, none, some w5, some w905, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12777, some w139, some w202, some w2075, none, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, some w1693, some w13104, some w11627,
  none, none, none, some w2741, some w6100, some w277, none, none, some w16, some w13260, none, none,
  none, none, some w73, some w22, some w2291, some w7376, some w3544, some w1506, none, none, none, none,
  none, some w87, some w21, some w1692, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, some w4611, some w15499, none, none, none, none, none, none, none, some w15224,
  some w5568, none, none, none, none, none, none, none, none, none, some w15326, some w5288,
  none, none, none, none, none, none, none, none, none, some w15388, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11186
]
private def group51_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434991899425, 517983061345, 591147779425, 0,
  728121033265, 0, 0, 251665864210, 298089816850, 369697064770, 434991899410, 517983003970, 591146669170,
  0, 728118944050, 0, 0, 0, 297982724515, 369673865635, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729116513, 18630613553, 22675039009, 27186993713, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946666818, 40924176690, 45507434002, 0, 0, 0, 17740302755, 23104817571, 27181681059,
  0, 0, 40926265875, 45507434003, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937748, 36946667300, 40921929300, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390601302, 45507420950, 0, 0,
  0, 0, 0, 0, 0, 36946666823, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855288, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778393993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736157253
]⟩

private def group51_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559301655, group51_pathWords13, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords13.checked 17901559301655 = true from checked_of_cells (cells := group51_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w11647, some w84, some w634, some w499, none, some w4867, none, none,
  some w26, some w2, some w698, some w83, some w793, some w549, none, some w50, none, none, none, none,
  some w8007, some w458, none, none, none, some w741, none, none, none, none, some w27, none,
  some w72, some w97, none, none, none, none, none, none, none, some w31, none, some w252,
  none, some w800, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w6562, none, none, none, none,
  none, none, none, none, none, none, some w7006, none, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, some w1067,
  some w6147, some w4831, none, none, some w3142, some w51, some w203, some w692, none, some w1273, some w124, some w88,
  none, none, none, some w1967, some w767, some w8483, none, none, some w2895, some w93, none, none,
  none, none, some w201, some w82, some w582, some w266, some w343, some w1451, none, none, none, none,
  none, some w239, some w86, some w1692, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w28061, some w774, some w9411, none, none, none, none, none, none, none, some w2502,
  some w7953, none, none, none, none, none, none, none, none, none, some w2546, some w7418,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25741
]
private def group51_pathWords14 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 369965500225, 434991899425, 517983069505, 591147787585, 0,
  728118944305, 0, 0, 251665994770, 298089816850, 361107130210, 434991899410, 517982995810, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 369925523875, 434884807075, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146411845, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 36946732353,
  40924176945, 45507434017, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18625300899, 22567946659, 26328140195,
  0, 0, 40924176915, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 41390601812, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946659110, 40921928790, 45507416870, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390724647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213542
]⟩

private def group51_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559302671, group51_pathWords14, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords14.checked 17901559302671 = true from checked_of_cells (cells := group51_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, some w84, none, some w6565, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w549, none, some w207, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, some w1503, none,
  some w1646, some w8641, none, none, none, some w51, some w203, some w5529, none, some w607, some w1621, some w88,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w239, some w86, some w1692, some w564, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w10366, none, none, none, none, none, none, none, some w268,
  some w4373, none, none, none, none, none, none, none, none, none, some w337, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, none, none, none, some w9162, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group51_pathWords15 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 434991899425, 0, 591151843105, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 591146538610,
  0, 728118944530, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 32373957953, 0,
  40924177185, 45507434033, 0, 0, 0, 18630613554, 22675038994, 26752873490, 0,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507416630, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 0, 0, 0, 2741444933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group51_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559304719, group51_pathWords15, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group51_pathWords15.checked 17901559304719 = true from checked_of_cells (cells := group51_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w6565, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, some w905, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w3389, none, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w692, some w254, some w9323, some w1621, some w3692,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w4611, some w1923, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4962, some w149, none, some w4751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, none, some w2429, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group51_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591151843105, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 26752873505, 0, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36946990194, 40924177170, 45507434034, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390601302, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417189937, 1737073441, 0,
  2269471521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 0, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group51_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559304727, group51_pathWords16, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group51_pathWords16.checked 17901559304727 = true from checked_of_cells (cells := group51_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1362, some w84, none, some w499, none, none, none, none,
  some w26, some w2, some w1361, some w83, none, some w549, none, some w50, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, some w833, some w1176,
  none, some w7513, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w202, some w2387, none, some w9317,
  some w1299, none, none, none, some w1478, some w359, some w203, some w2386, none, some w10235, some w124, some w88,
  none, none, none, none, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w2677, some w2545, some w929, none, none, none, none, none, none,
  some w1420, some w10234, some w774, some w5051, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w7756, none, none,
  some w4962, none, none, some w14665, none, none, none, none, none, none, some w2380, none,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group51_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 370567389985, 434991899425, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 0, 728116696165, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 22675039009, 26970006305, 0, 36946736705,
  41391973697, 0, 0, 0, 15729124370, 18916942610, 22675038994, 26970006290, 0,
  36946658930, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946736709, 41390601797, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940550, 36946650950, 40921928790, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312769, 0, 0, 1417189937, 0, 0,
  2309171009, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group51_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559308815, group51_pathWords17, 3, [0, 1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group51_pathWords17.checked 17901559308815 = true from checked_of_cells (cells := group51_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w139, some w202, some w2075, none, some w28124,
  some w418, some w41, none, none, some w17, some w51, some w203, some w692, none, some w246, none, none,
  none, none, none, some w522, none, some w8486, none, none, some w16, some w6188, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w7401, some w2993, none, none, none, none,
  none, some w146, some w21, some w1066, some w896, some w189, none, none, none, none, none, none,
  some w159, some w28123, some w181, some w1003, none, none, none, none, none, none, none, some w5275,
  some w35, none, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8381, some w472, none, some w2661, none, none,
  none, none, none, none, none, some w1787, none, some w24465, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group51_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 18630613553, 22675039009, 27186993713, 0, 36947051809,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 0, 0, 0, 0, 0, 17807411619, 0, 27150223779,
  0, 0, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 41390593652, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36947051094, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1379571828, 1737073444, 0, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 2309190693, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group51_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559366295, group51_pathWords18, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group51_pathWords18.checked 17901559366295 = true from checked_of_cells (cells := group51_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w6544, none, none, none, some w11, none, none,
  some w26, some w2, some w285, some w5886, none, none, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, some w580, none, none, none, none, none, some w2997, none, none,
  none, none, none, none, none, none, none, none, some w3307, some w31631, none, none,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, none, none, none, none,
  none, some w41, none, none, some w1477, some w273, none, none, none, none, none, some w88,
  none, none, none, some w11258, none, none, none, none, none, some w333, none, none,
  none, none, none, none, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7760, some w14473, some w2485,
  none, none, none, none, none, some w1671, none, none, some w14474, some w2242, none, none,
  none, none, none, some w2488, none, none, none, some w23495, none, none, none, none,
  none, some w14855, none, none, none, none, none, none, none, none, none, some w10100
]
private def group51_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435815068225, 0, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 591146526070, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 0, 0, 0, 0,
  0, 45507564577, 0, 0, 15729120274, 18648507154, 0, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 17487595939, 0, 0,
  0, 0, 0, 45507494419, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 628660785, 983069985, 1165531697, 0, 0, 0,
  0, 0, 2844218401, 0, 0, 983070018, 1165531698, 0, 0,
  0, 0, 0, 2844218386, 0, 0, 0, 1113033123, 0,
  0, 0, 0, 0, 2844217875, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844217876
]⟩

private def group51_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559497375, group51_pathWords19, 2, [0, 1, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords19.checked 17901559497375 = true from checked_of_cells (cells := group51_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1644, none,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, none, some w85, some w993,
  none, none, none, some w522, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, none, some w1554, some w6970, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w7760, none, some w2485,
  none, none, none, none, none, some w1671, none, none, none, some w2242, none, none,
  none, none, none, some w9191, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group51_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373949729, 0,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 0, 40926257460, 45507486004, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 628660785, 0, 1165531697, 0, 0, 0,
  0, 0, 2844218401, 0, 0, 0, 1165531698, 0, 0,
  0, 0, 0, 2844218418, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group51_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559497399, group51_pathWords20, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group51_pathWords20.checked 17901559497399 = true from checked_of_cells (cells := group51_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1690, none,
  some w79, some w41, none, none, some w436, some w273, some w15, some w303, some w1413, none, none, some w1132,
  none, none, none, some w10114, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w895, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w14444, none, some w2485,
  none, some w149, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group51_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373941329, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18648507154, 23211909906, 27238441746, 32373937474,
  0, 0, 45507563826, 0, 0, 0, 17739254179, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373940564, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312785, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group51_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559497303, group51_pathWords21, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group51_pathWords21.checked 17901559497303 = true from checked_of_cells (cells := group51_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, some w431, some w19691, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, some w19987, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, some w185, none, some w19984,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, some w14, some w302, none, none,
  none, some w973, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, none, none, some w1196, none, none, none, none,
  none, some w87, none, none, none, some w2128, none, none, none, none, none, none,
  none, none, none, some w19323, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  some w3806, some w149, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, some w14856,
  none, none, none, none, none, some w1614, none, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, some w12744
]
private def group51_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 517983196705, 591149757985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 728120041780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119914790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 45507494689, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507552069, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507494694, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 1468637985, 1737073441, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 2844218916, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844218406
]⟩

private def group51_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559499319, group51_pathWords22, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords22.checked 17901559499319 = true from checked_of_cells (cells := group51_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w19448, some w634, some w19687, none, none, none, none,
  some w26, some w2, some w698, none, some w793, some w19683, none, some w50, none, none, none, some w19356,
  some w609, some w19447, none, none, none, some w56, none, none, none, none, some w27, some w782,
  some w72, some w5080, none, some w19988, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w34, some w906, none, some w19983,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17987, some w14893, some w274, some w14, some w302, none, some w1067,
  some w18964, some w19325, none, none, some w1477, some w273, some w15, some w303, none, some w1273, some w124, some w88,
  none, none, none, some w1173, none, none, none, none, some w123, some w15504, none, none,
  none, none, some w1582, some w82, some w582, some w266, some w18888, some w19324, none, none, none, none,
  none, some w239, some w86, some w6483, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w18885, some w19322, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w5514,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group51_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 421889865025, 517983069505, 591147726145, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591146538850,
  0, 728121033010, 0, 0, 0, 279816145315, 361086028195, 421248076195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  517982987860, 591146411860, 0, 728120042260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728119907110, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10292337201, 15729120801, 18648507169, 23211909921, 27238441761, 0, 36946732353,
  41391912257, 45507502641, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926265635, 45507502611, 0, 0, 0, 0, 23498207764,
  27793175060, 32373941844, 36946650708, 40925274900, 45507502612, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650741, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40925139750, 45507494182, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group51_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559499279, group51_pathWords23, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords23.checked 17901559499279 = true from checked_of_cells (cells := group51_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w2182, some w31642, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, some w185, none, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1690, some w28086,
  some w79, some w41, none, none, some w436, some w273, some w15, some w303, some w1413, some w28070, none, some w1132,
  none, none, none, some w10114, some w2073, some w26611, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w895, some w4163, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w6483, none, some w2304, none, none, none, none, none, none,
  some w479, some w3995, some w1250, some w30053, none, none, none, none, none, none, none, some w286,
  some w4815, none, none, none, none, none, none, none, none, none, some w355, some w4010,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group51_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517983000100, 591146612260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373941329, 36946732881,
  40926265905, 45507564577, 0, 0, 15729124626, 18648507154, 23211909906, 27238441746, 32373937474,
  36946663266, 0, 45507563826, 0, 0, 0, 17739254179, 21783611811, 26329188771,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373940564, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650741, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 41390589302, 45507482406, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390785127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group51_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559499351, group51_pathWords24, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group51_pathWords24.checked 17901559499351 = true from checked_of_cells (cells := group51_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w28108,
  some w79, some w141, none, none, some w17, some w273, some w15, some w303, none, none, none, some w142,
  none, none, none, some w10115, some w319, some w8484, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w1620, some w28109, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w6483, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w1250, some w30055, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  some w3806, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, none,
  none, none, none, none, none, some w11080
]
private def group51_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36946933281,
  40926265905, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 45507564306, 0, 0, 0, 17823140259, 22588918179, 26379520419,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373954084, 36946933284, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650741, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41390589302, 45507490086, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 1468637985, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1648007285
]⟩

private def group51_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559499543, group51_pathWords25, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group51_pathWords25.checked 17901559499543 = true from checked_of_cells (cells := group51_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w31651, none, some w11, none, none,
  none, some w2, none, some w30498, some w1117, some w31643, none, none, none, none, none, some w30195,
  some w1252, some w30492, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w401, some w13384, none, some w33007, none, none, none, none, none, some w4, none, none,
  none, some w1177, none, none, none, none, none, none, some w5, some w185, none, some w33004,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w2123,
  some w79, some w41, none, none, some w26102, some w273, some w15, some w303, none, some w1693, some w28710, some w30060,
  none, none, none, some w2741, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2291, some w1109, some w28593, some w30059, none, none, none, none,
  none, some w87, some w21, some w28079, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, some w28589, some w30056, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w3383,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group51_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 591147587425, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 417594897730, 517983003970, 591146677570,
  0, 0, 0, 0, 0, 283842677155, 361337686435, 417221544355, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517983049300, 591147394900, 0, 728120038180, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119911190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729120786, 18648507154, 23211909906, 27238441746, 0,
  36946666818, 41390863682, 45507502386, 0, 0, 0, 17740302755, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373937748, 36946712148, 40925270820, 45507502372, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712181, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40925143830, 45507494422, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group51_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559498263, group51_pathWords26, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords26.checked 17901559498263 = true from checked_of_cells (cells := group51_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w5606, some w59, some w4650, none, some w11, none, none,
  some w26, some w2, some w285, some w11659, some w422, some w11722, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, some w10481, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, some w906, none, some w4442,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1503, some w188,
  some w6948, some w4185, none, none, some w1477, some w273, some w15, some w303, some w254, some w607, some w15339, some w4627,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w1582, some w82, none, none, some w15296, some w546, none, none, none, none,
  none, some w239, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, some w5565, some w13261, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group51_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 428045980705, 517983327265, 591151977505, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 428045980690, 517983327250, 591151977490,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 728120046100, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373957953, 36946990113,
  41396163617, 45507502881, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32373957954,
  36946990098, 41396163602, 45507502866, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 40925278740, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40925143350, 45507494198, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group51_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559501343, group51_pathWords27, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group51_pathWords27.checked 17901559501343 = true from checked_of_cells (cells := group51_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, some w59, some w4650, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, some w14, some w302, none, none,
  none, some w973, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, none, none, none, some w475, none, none, none, none, none, none,
  none, none, none, some w5301, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  some w3806, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, some w1051,
  none, none, none, none, none, some w1614, none, none, none, some w4131, none, none,
  none, none, none, none, none, none, none, some w17963
]
private def group51_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 517983327265, 591151977505, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 45507494689, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507555909, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 1468637985, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844218422
]⟩

private def group51_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559501367, group51_pathWords28, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords28.checked 17901559501367 = true from checked_of_cells (cells := group51_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w3333, none, none,
  some w26, some w2, none, some w11659, some w422, some w11722, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w782,
  some w2692, some w31683, none, some w10481, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, some w906, none, some w11786,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w274, none, some w302, none, none,
  none, some w4185, none, none, none, some w273, none, some w303, none, none, none, some w4627,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w546, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w15503, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7760, none, some w2485,
  none, some w149, none, none, none, some w244, none, none, none, some w2242, none, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w25186,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17962
]
private def group51_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 428045980690, 517983327250, 591151977490,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  517983326740, 591151976980, 0, 728120046100, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728119906870, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18648507169, 0, 27238441761, 0, 0,
  0, 45507502881, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 0, 45507502866, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507486006, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 628660785, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2741457428, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844217910
]⟩

private def group51_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559501455, group51_pathWords29, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords29.checked 17901559501455 = true from checked_of_cells (cells := group51_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1673, some w188,
  some w6948, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w6934, none, some w4627,
  none, none, none, some w522, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w1541, some w28119, some w6148, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w5565, some w15503, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17962
]
private def group51_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373957921, 36946990113,
  41396163617, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946998594, 0, 45507502866, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373957924, 36946998564, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40925143350, 45507486006, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844217910
]⟩

private def group51_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559501463, group51_pathWords30, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords30.checked 17901559501463 = true from checked_of_cells (cells := group51_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w5606, some w59, some w4650, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, some w14, some w302, none, none,
  none, some w4185, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, none, none, none, some w475, none, none, none, none, none, none,
  none, none, none, some w5301, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  some w3806, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, some w1051,
  none, none, none, none, none, some w11080, none, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, some w12744
]
private def group51_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 428045980705, 517983327265, 591151977505, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 45507502881, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507555909, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 1468637985, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 1648007285, 0, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844218406
]⟩

private def group51_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559503383, group51_pathWords31, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords31.checked 17901559503383 = true from checked_of_cells (cells := group51_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w1798, some w137, some w2033, some w8040, some w31656, none, some w5635, none, none,
  some w26, some w1797, some w136, some w2032, some w6992, some w31636, none, some w50, none, none, none, some w476,
  some w6974, some w30516, none, none, none, some w4664, none, none, none, none, some w27, some w782,
  some w1699, some w19682, none, some w580, none, none, none, none, none, some w31, some w833, some w6563,
  none, some w7027, none, none, none, none, none, none, some w1454, some w906, none, some w33003,
  none, none, none, none, none, none, none, some w5900, none, none, none, none,
  none, none, none, none, none, none, some w5907, none, none, none, none, none,
  none, none, none, none, none, some w5914, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1582, some w82, none, none, none, some w920, none, none, none, none,
  none, some w146, none, none, none, some w9412, none, none, none, none, none, none,
  none, none, none, some w30054, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12506, some w1569, none, none, none, some w10100,
  none, none, none, none, none, some w1787, none, none, none, some w25093, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group51_pathWords32 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 302116348705, 362514326305, 430965367585, 517983065665, 591147660865, 0,
  728120971825, 0, 0, 251665994770, 302116348690, 362514326290, 430965367570, 517982996050, 591146542930,
  0, 728121033010, 0, 0, 0, 279800416675, 352529648035, 429804456355, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 435815068180,
  517982987620, 591146407780, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386485, 0, 728120955685, 0, 0, 0, 0,
  0, 0, 517982987590, 591147386230, 0, 728119783750, 0, 0, 0,
  0, 0, 0, 0, 591147386455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265161080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637927305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 45507559717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507486022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637972, 1737073428, 0, 0, 0, 2844217876, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2736866933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group51_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559505551, group51_pathWords32, 2, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords32.checked 17901559505551 = true from checked_of_cells (cells := group51_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, none, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w1699, some w19682, none, none, none, none, none, none, none, some w4, some w211, some w2913,
  none, none, none, none, none, none, none, none, some w1454, some w185, none, none,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, some w352, some w4599, none, none, none, none, none, none,
  none, some w146, some w21, some w871, none, none, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w286,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, some w515, some w2661, none, none,
  none, none, none, none, none, some w1787, some w2282, some w631, none, none, none, none,
  none, none, none, none, some w4968, some w4974, none, none, none, none, none, none,
  none, none, none, some w14664
]
private def group51_pathWords33 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 0, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987620, 591146407780, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36946650468, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650213, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 2023371044, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 2023371045, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334, 2309165638, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165655
]⟩

private def group51_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559505559, group51_pathWords33, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords33.checked 17901559505559 = true from checked_of_cells (cells := group51_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, some w3873, some w19695, none, some w2624, none, none,
  none, some w1797, some w136, some w2032, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, some w2913,
  none, some w3012, none, none, none, none, none, none, some w5, some w185, none, some w19982,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w7379,
  some w5032, some w141, none, none, some w17, some w273, some w15, some w303, some w6922, some w28110, some w4807, some w142,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w23, some w28588, some w19321, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group51_pathWords34 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 517983265825, 591150933025, 0,
  728120972065, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119841350, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36946928673,
  40926204705, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373954114,
  36946933314, 40926204690, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40925073990, 45507490374, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group51_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559505687, group51_pathWords34, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group51_pathWords34.checked 17901559505687 = true from checked_of_cells (cells := group51_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w30091, some w1, some w1798, some w137, some w2033, none, none, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, none, none, none, none, none, none, some w4, some w1244, some w2913,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w31630, none, none, none, none,
  none, none, none, none, none, none, some w32053, none, none, none, none, none,
  none, none, none, none, none, some w32446, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, some w582, some w266, none, none, none, none, none, none,
  none, some w87, some w21, some w2813, none, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w286,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, some w515, some w7797, none, none,
  none, none, none, none, none, some w11080, some w1139, some w631, none, none, none, none,
  none, none, none, none, some w2326, some w4974, none, none, none, none, none, none,
  none, none, none, some w5216
]
private def group51_pathWords35 : PathTable 10 := ⟨#[
  0, 164374288945, 251665994785, 302116348705, 362514326305, 430965367585, 0, 0, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146403445, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249555320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388235145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 32373941844, 36946650708, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 2023371044, 2309170772, 0, 0, 0, 0, 0,
  0, 0, 1648007285, 2023371333, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 2309165638, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263
]⟩

private def group51_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559507479, group51_pathWords35, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords35.checked 17901559507479 = true from checked_of_cells (cells := group51_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, some w59, some w4650, none, some w19986, none, none,
  none, some w1797, some w136, some w2032, none, none, none, some w19985, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, some w211, some w2913,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w2211, some w188,
  some w18887, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w6934, some w18886, some w4627,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group51_pathWords36 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 517983327265, 591151977505, 0,
  728119927585, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 728119927570, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373957665, 36946990113,
  40925160225, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946998594, 40925160210, 45507502866, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group51_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559509527, group51_pathWords36, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group51_pathWords36.checked 17901559509527 = true from checked_of_cells (cells := group51_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w499, none, some w11, none, none,
  some w26, some w2, some w285, some w5886, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4414,
  none, none, none, none, none, none, none, none, some w34, some w31632, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w6932,
  some w79, some w41, none, none, some w1477, some w273, some w15, some w303, none, some w5558, some w124, some w88,
  none, none, none, none, some w767, some w277, none, none, some w16, some w333, none, none,
  none, none, some w1582, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w284, some w7405, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w5494, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group51_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146526550, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946736449,
  40926265905, 45507564577, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36946658674, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390712677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group51_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559562783, group51_pathWords37, 3, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group51_pathWords37.checked 17901559562783 = true from checked_of_cells (cells := group51_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w11668, none, some w549, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, some w31664, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, some w15, some w303, none, some w5558, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1582, some w82, none, some w407, none, none, none, none, none, none,
  none, some w239, none, some w284, none, none, none, none, none, none, none, none,
  none, some w90, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, some w7778, some w312,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12506, some w1569, none, some w5494, none, none,
  none, none, none, none, none, some w1614, none, some w1686, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group51_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 435815068690, 0, 591146538610,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591149475670, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 23211909906, 27238441746, 0,
  36946658674, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946736724, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 1468637970, 1737073426,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637972, 1737073428, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group51_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559562799, group51_pathWords38, 2, [1, 3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords38.checked 17901559562799 = true from checked_of_cells (cells := group51_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w5559,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w1199, some w85, some w993,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w5494, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group51_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946859809,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36946859634, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group51_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559562807, group51_pathWords39, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group51_pathWords39.checked 17901559562807 = true from checked_of_cells (cells := group51_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w3311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, some w6932,
  some w1299, none, none, none, some w1477, some w273, some w15, some w303, none, some w5558, some w124, some w88,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w93, none, none,
  none, none, some w1582, some w82, some w895, some w28090, some w6502, some w9409, none, none, none, none,
  none, some w400, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w479, some w90, some w774, some w2903, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w6858, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407
]
private def group51_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591147787540, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36946736449,
  41391973697, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36946658674, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 32373940564, 36946736404, 41391973652, 45507293524, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309169492, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494
]⟩

private def group51_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559562831, group51_pathWords40, 3, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords40.checked 17901559562831 = true from checked_of_cells (cells := group51_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w6207, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5619, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1690, some w4359,
  some w79, some w41, none, none, some w436, some w273, some w15, some w303, some w1413, some w3842, none, some w1132,
  none, none, none, some w2742, none, some w2885, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w895, some w28069, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w284, none, none, none, none, none, none, none, none,
  some w479, some w23, some w8582, some w2903, none, none, none, none, none, none, none, some w6138,
  some w35, none, none, none, none, none, none, none, none, none, some w6500, some w37,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, some w14444, none, some w2656,
  none, some w149, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group51_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373941329, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18648507154, 23211909906, 27238441746, 32373937474,
  36946663026, 0, 45507563826, 0, 0, 0, 18541414819, 0, 27131349411,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373940564, 36946663204, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390785142, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312785, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group51_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559562839, group51_pathWords41, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group51_pathWords41.checked 17901559562839 = true from checked_of_cells (cells := group51_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, none, some w600, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w97, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w274, none, some w302, none, some w6932,
  none, none, none, none, none, some w273, none, some w303, none, some w5558, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w407, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7760, none, some w2485,
  none, some w149, none, some w17574, none, none, none, none, none, some w2242, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w3379, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group51_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18648507169, 0, 27238441761, 0, 36946736449,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  36946658674, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36946736724, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 628660785, 0, 1165531697, 0, 1737073441, 0,
  2309170497, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271552276, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group51_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559562895, group51_pathWords42, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords42.checked 17901559562895 = true from checked_of_cells (cells := group51_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w477, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w274, some w14, some w302, none, some w1575,
  some w1299, some w141, none, none, some w1477, some w273, some w15, some w303, some w851, some w5558, some w124, some w142,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w28107, some w684, some w8642, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, none, none, none, none, none, none, none, none, none, some w3851, some w114,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, some w7838, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w6075,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group51_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36946929441,
  41391973697, 45507564321, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32373953554,
  36946658674, 40926265650, 45507564306, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946932244, 40926261780, 45507490324, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 2844218130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2740351508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group51_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559563023, group51_pathWords43, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group51_pathWords43.checked 17901559563023 = true from checked_of_cells (cells := group51_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w13315, none, some w549, none, some w50, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  some w401, some w31661, none, some w2570, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, some w31660, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, some w273, none, some w303, none, none, none, some w88,
  none, none, none, some w26116, none, some w26609, none, none, none, some w93, none, none,
  none, none, none, some w82, none, none, none, some w7433, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w2242, none, some w312,
  none, none, none, some w2488, none, none, none, some w9962, none, some w12508, none, none,
  none, some w5794, none, none, none, none, none, some w1569, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7837
]
private def group51_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 417777359410, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  517983049300, 591147783700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147783190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 0, 27238441746, 0,
  0, 0, 45507564562, 0, 0, 0, 17554704803, 0, 26111084963,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507286612, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1165531698, 0, 1737073426,
  0, 0, 0, 2844218386, 0, 0, 0, 1093110179, 0,
  1629981091, 0, 0, 0, 2844218387, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205846
]⟩

private def group51_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559563791, group51_pathWords44, 2, [1, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords44.checked 17901559563791 = true from checked_of_cells (cells := group51_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w11659, some w422, some w11722, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w31679, none, some w10481, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w906, none, some w11786,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, some w1503, some w28115,
  some w5028, some w4185, none, none, some w1477, some w273, some w15, some w303, none, some w607, some w15339, some w4627,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w3163, some w15296, some w546, none, none, none, none,
  none, some w239, some w86, some w284, some w564, some w929, none, none, none, none, none, none,
  some w232, some w90, some w18884, some w13261, none, none, none, none, none, none, none, some w1552,
  some w4373, none, none, none, none, none, none, none, none, none, some w1745, some w3173,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w25184,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group51_pathWords45 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 428045980690, 517983327250, 591151977490,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591151854100, 0, 728120046100, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728119906870, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 32373957953, 36946990881,
  40921949505, 45507502881, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36946990098, 41396163602, 45507502866, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946997780, 40925278740, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40925139510, 45507494198, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2741334548, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group51_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559566863, group51_pathWords45, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group51_pathWords45.checked 17901559566863 = true from checked_of_cells (cells := group51_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w188,
  some w6948, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w6934, none, some w4627,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w18742, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group51_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946990113,
  41396163617, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946998594, 0, 45507502866, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946990884, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group51_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559566871, group51_pathWords46, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group51_pathWords46.checked 17901559566871 = true from checked_of_cells (cells := group51_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w1798, some w137, some w2033, none, some w499, none, none, none, none,
  some w26, some w1797, some w136, some w2032, none, some w31634, none, some w50, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w97, none, none, none, none, none, none, none, some w31, some w833, some w1176,
  none, some w7513, none, none, none, none, none, none, some w34, some w9462, none, some w506,
  none, none, none, none, none, none, none, some w5900, none, none, none, none,
  none, none, none, none, none, none, some w5907, none, none, none, none, none,
  none, none, none, none, none, some w5914, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, some w6932,
  some w1299, none, none, none, some w1477, some w273, some w15, some w303, none, some w5558, some w124, some w88,
  none, none, none, none, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w2677, some w2545, some w929, none, none, none, none, none, none,
  some w1420, some w11446, some w15322, some w5051, none, none, none, none, none, none, none, some w1552,
  some w15330, none, none, none, none, none, none, none, none, none, some w1745, some w15390,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w5494, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11134
]
private def group51_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 302116348705, 362514326305, 430965367585, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 302116348690, 362514326290, 430965367570, 0, 591146542450,
  0, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 0, 728116696165, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415430, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265161080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637927305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36946736449,
  41391973697, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36946658674, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946736709, 41390601797, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940550, 36946736454, 41390601542, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572567, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789870456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169478
]⟩

private def group51_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559570959, group51_pathWords47, 3, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group51_pathWords47.checked 17901559570959 = true from checked_of_cells (cells := group51_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w311, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w8551,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, some w10236, some w1694, none,
  none, none, none, none, some w1741, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w87, some w21, some w958, none, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w11133, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658
]
private def group51_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946724209,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36946670914, 41390925122, 0, 0, 0, 0, 0, 22583675299, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309166932, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646
]⟩

private def group51_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559530007, group51_pathWords48, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group51_pathWords48.checked 17901559530007 = true from checked_of_cells (cells := group51_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, some w473, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w2459, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w274, some w14, some w302, some w1572, some w1586,
  none, some w1037, none, none, some w1477, some w273, some w15, some w303, some w1270, some w13043, some w1091, some w88,
  none, none, none, some w11258, none, none, none, none, some w123, some w176, none, none,
  none, none, some w1582, some w82, some w352, some w28127, some w5035, some w920, none, none, none, none,
  none, some w146, some w86, none, none, some w739, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group51_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591152960020, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18648507169, 23211909921, 27238441761, 32373941569, 36947060001,
  0, 45507564081, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32373937234,
  36947055634, 41397146642, 45507564562, 0, 0, 0, 17487595939, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23498207764,
  27793175060, 32373936724, 36947055124, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group51_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559628431, group51_pathWords49, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords49.checked 17901559628431 = true from checked_of_cells (cells := group51_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells50 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group51_pathWords50 : PathTable 10 := ⟨#[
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
  36947060034, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group51_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559628567, group51_pathWords50, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group51_pathWords50.checked 17901559628567 = true from checked_of_cells (cells := group51_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, some w10115, some w319, some w8484, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w582, some w28129, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, none, some w189, none, none, none, none, none, none,
  some w96, some w28128, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, some w7272, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w12589, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group51_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 17823140259, 22588918179, 26379520419,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373941844, 36947056164, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36947055654, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  2309191201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309191204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group51_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559630359, group51_pathWords51, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords51.checked 17901559630359 = true from checked_of_cells (cells := group51_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w6063, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group51_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309191252, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group51_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559693847, group51_pathWords52, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group51_pathWords52.checked 17901559693847 = true from checked_of_cells (cells := group51_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells53 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8440
]
private def group51_pathWords53 : PathTable 10 := ⟨#[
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
  36946929474, 0, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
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

private def group51_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559759639, group51_pathWords53, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group51_pathWords53.checked 17901559759639 = true from checked_of_cells (cells := group51_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w4650, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, some w1560, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, some w202, some w302, none, none,
  none, some w4185, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, none, none, none, some w475, none, none, none, none, none, none,
  none, none, none, some w1923, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  some w3806, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, some w1051,
  none, none, none, none, none, some w5769, none, none, none, some w4758, none, none,
  none, none, none, none, none, none, none, some w6881
]
private def group51_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591151977505, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 22675039009, 27238441761, 0, 0,
  0, 45507502881, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507555909, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 1468637985, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 1672054597, 0, 0, 0, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213814
]⟩

private def group51_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559763479, group51_pathWords54, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords54.checked 17901559763479 = true from checked_of_cells (cells := group51_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w499, none, none, none, none,
  some w26, some w2, none, some w83, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, none, some w274, none, some w302, none, some w6932,
  none, none, none, none, none, some w273, none, some w303, none, some w5558, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w407, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7756, none, some w2110,
  none, some w149, none, some w14665, none, none, none, none, none, some w3375, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w5494, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group51_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 0, 18648507169, 0, 27238441761, 0, 36946736449,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  36946658674, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36946736724, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312769, 0, 1200202529, 0, 1737073441, 0,
  2309171009, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group51_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559824911, group51_pathWords55, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group51_pathWords55.checked 17901559824911 = true from checked_of_cells (cells := group51_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w884, some w143, none, some w443, some w11, none, none,
  some w26, some w2, some w285, some w661, some w624, none, some w527, some w50, none, none, none, some w1026,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, some w344,
  some w3707, none, some w3006, some w667, none, none, none, none, none, some w10402, none, none,
  some w4205, none, none, none, none, none, none, none, some w11699, none, some w3090, none,
  none, none, none, none, none, none, none, some w11720, none, some w604, none, none,
  none, none, none, none, none, none, some w11748, none, none, none, none, none,
  none, none, none, none, none, some w11762, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, some w483, some w1690, none,
  some w79, some w41, none, none, some w436, some w51, some w15, some w1035, some w1413, none, some w124, some w88,
  none, none, none, some w4985, none, some w755, some w2255, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w895, none, some w1225, some w4822, none, none, none, none,
  none, some w400, some w11382, none, some w282, some w8597, none, none, none, none, none, none,
  some w479, some w13034, some w7406, some w1055, none, none, none, none, none, none, none, some w662,
  some w13129, some w2605, none, none, none, none, none, none, none, none, some w711, some w13179,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6866
]
private def group51_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801745, 508218087985, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797890, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 283826948515, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690800980,
  508168935460, 0, 662272697620, 728121021220, 0, 0, 0, 0, 0,
  444690801685, 0, 0, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983060310, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591147570535, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662268106360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700685051785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 27181750833, 32373941329, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174850, 32373937474,
  0, 40926265650, 45507564562, 0, 0, 0, 17538976163, 0, 27180304803,
  31760484771, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 0, 40926253860, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373941269, 0, 41390606181, 43776116581, 0, 0, 0,
  0, 0, 0, 32373940566, 36946723158, 41390712950, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391756647, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43792815736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736079497
]⟩

private def group51_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167327, group51_pathWords56, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords56.checked 17901563167327 = true from checked_of_cells (cells := group51_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, some w1491, some w624, none, some w32137, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w30895, none, some w3006, some w1781, none, none, none, none, none, some w31, none, none,
  some w5086, none, none, none, none, none, none, none, some w34, none, some w11749, none,
  none, none, none, none, none, none, none, some w39, none, some w32909, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, none, none, none, none,
  some w80, some w2764, none, none, none, some w51, none, none, none, none, some w85, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3545, some w4822, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, some w12445, none, some w1281,
  none, none, none, none, some w2163, some w2664, none, none, none, some w23500, none, none,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5220, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12666
]
private def group51_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690810130, 508216715650, 0,
  662298781570, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508167756340, 0, 662272697620, 728121020980, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662302697590, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033924455, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 0, 0, 0, 0,
  40926266145, 43827755041, 0, 0, 0, 18630613554, 0, 0, 0,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926253620, 43797406996, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 678843441, 0, 1164411441, 0, 0, 0,
  0, 2557891633, 2844222785, 0, 0, 0, 1125476226, 0, 0,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739212937
]⟩

private def group51_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167343, group51_pathWords57, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group51_pathWords57.checked 17901563167343 = true from checked_of_cells (cells := group51_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w884, some w627, none, some w485, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, none, some w2920, some w667, none, none, none, none, none, some w1800, none, none,
  none, none, none, none, none, none, none, none, some w2908, none, some w11749, none,
  none, none, none, none, none, none, none, some w2914, none, some w13487, none, none,
  none, none, none, none, none, none, some w2921, none, none, none, none, none,
  none, none, none, none, none, some w2924, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w448, some w1690, none,
  some w80, some w41, none, none, some w436, some w51, some w15, none, some w4351, none, some w85, some w1132,
  none, none, none, none, none, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w10190, none, some w282, none, none, none, none, none, none, none,
  some w479, some w13038, none, some w15479, none, none, none, none, none, none, none, some w662,
  some w13134, some w2605, none, none, none, none, none, none, none, none, some w711, some w13184,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w25677, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w12722,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12666
]
private def group51_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690801745, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983183190, 0, 662302697590, 0, 0, 0, 0,
  0, 0, 0, 0, 591149536615, 0, 728034907495, 0, 0,
  0, 0, 0, 0, 0, 0, 662299563640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701188368265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27793175585, 32373941329, 0,
  40926266145, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  0, 40926266130, 45507563826, 0, 0, 0, 0, 0, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373948949, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946846038, 0, 45502181718, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41393722727, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43824273016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 2843882577, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2843881812, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739212937
]⟩

private def group51_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167351, group51_pathWords58, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group51_pathWords58.checked 17901563167351 = true from checked_of_cells (cells := group51_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, some w143, none, some w443, some w11, none, none,
  some w26, some w2, some w285, some w600, some w624, none, some w527, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, some w109,
  some w4846, none, some w62, some w580, none, none, none, none, none, some w2997, none, none,
  some w4205, none, none, none, none, none, none, none, some w3307, none, some w5353, none,
  none, none, none, none, none, none, none, some w3309, none, some w604, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w483, some w2598, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1270, none, some w124, some w88,
  none, none, none, some w522, none, some w755, some w248, none, some w16, some w176, none, none,
  none, none, some w201, some w82, some w352, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w5261, none, some w282, some w8597, none, none, none, none, none, none,
  some w159, some w5836, some w7406, some w1055, none, none, none, none, none, none, none, some w200,
  some w6499, some w1144, none, none, none, none, none, none, none, none, some w234, some w6956,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group51_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 508218087985, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 0, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27181750833, 31761930801, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 17807411619, 0, 27180304803,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 0, 41390606181, 43776116581, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 41390712950, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776104056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group51_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167391, group51_pathWords59, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group51_pathWords59.checked 17901563167391 = true from checked_of_cells (cells := group51_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, some w600, some w624, none, some w527, some w12, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w109,
  some w4846, none, some w62, some w580, none, none, none, none, none, some w2307, none, none,
  some w5086, none, none, none, none, none, none, none, some w2456, none, some w5353, none,
  none, none, none, none, none, none, none, some w2458, none, some w604, none, none,
  none, none, none, none, none, none, some w2465, none, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w2668, some w1644, none,
  some w80, some w2764, none, none, none, some w51, some w15, some w1845, some w1270, none, some w85, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w8507, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w7357, none, some w282, some w8609, none, none, none, none, none, none,
  some w159, some w7928, some w11521, some w1055, none, none, none, none, none, none, none, some w200,
  some w8587, some w1144, none, none, none, none, none, none, none, none, some w234, some w7977,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w10040, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group51_pathWords60 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 508216715650, 0,
  662251595650, 728121033490, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 0, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690809125, 0, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27182929953, 32373949729, 0,
  40926266145, 43827755041, 0, 0, 0, 18630613554, 23211909906, 27793175570, 32373937234,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 31761930804, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373948709, 0, 41390606181, 43823302501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946842198, 41393662070, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41393661287, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43823289976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891121, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group51_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167407, group51_pathWords60, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group51_pathWords60.checked 17901563167407 = true from checked_of_cells (cells := group51_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w448, some w1644, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, some w1619, none, some w85, some w204,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w8507, none, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w11523, some w1356, none, none, none, none, none, none, none, some w200,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group51_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175585, 32373949729, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 31763704194,
  0, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31761930804, 0, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41393924214, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group51_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167415, group51_pathWords61, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group51_pathWords61.checked 17901563167415 = true from checked_of_cells (cells := group51_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, none, some w600, some w624, none, some w527, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w6985,
  some w4846, none, some w3006, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w5353, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w51, none, none, some w1270, none, none, some w88,
  none, none, none, some w4985, none, none, some w2255, none, none, some w176, none, none,
  none, none, none, none, some w7356, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2605, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, some w17249, none, none,
  some w17471, none, none, some w1641, none, none, none, some w5764, none, none, some w24012, none,
  none, some w17934, none, none, none, none, none, none, some w1685, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9183
]
private def group51_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690801940,
  508190892820, 0, 662272697620, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 0, 0, 32373937234,
  0, 0, 45507564562, 0, 0, 0, 17538976163, 0, 0,
  31760484771, 0, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 32373941524, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 1158916482, 0, 0,
  2023371090, 0, 0, 2844222738, 0, 0, 0, 1164411411, 0,
  0, 1985120675, 0, 0, 2843890707, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874663
]⟩

private def group51_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167439, group51_pathWords62, 2, [1, 2, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group51_pathWords62.checked 17901563167439 = true from checked_of_cells (cells := group51_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group51_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  some w3707, none, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w483, some w2598, none,
  some w79, some w41, none, none, some w436, some w51, some w15, some w3274, some w1413, none, some w4613, some w1132,
  none, none, none, some w522, none, none, some w2255, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w6921, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w282, none, none, none, none, none, none, none,
  some w479, some w23, some w15324, some w6172, none, none, none, none, none, none, none, some w662,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, some w24144, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850
]
private def group51_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  508168935460, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27181750833, 31761930801, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937474,
  0, 41390794626, 45507563826, 0, 0, 0, 17807411619, 0, 0,
  31760484771, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937444, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390778486, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 2023371345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094
]⟩

private def group51_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167447, group51_pathWords63, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group51_pathWords63.checked 17901563167447 = true from checked_of_cells (cells := group51_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch3 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group51_seed0, group51_seed1, group51_seed2, group51_seed3, group51_seed4, group51_seed5, group51_seed6, group51_seed7, group51_seed8, group51_seed9, group51_seed10, group51_seed11, group51_seed12, group51_seed13, group51_seed14, group51_seed15, group51_seed16, group51_seed17, group51_seed18, group51_seed19, group51_seed20, group51_seed21, group51_seed22, group51_seed23, group51_seed24, group51_seed25, group51_seed26, group51_seed27, group51_seed28, group51_seed29, group51_seed30, group51_seed31, group51_seed32, group51_seed33, group51_seed34, group51_seed35, group51_seed36, group51_seed37, group51_seed38, group51_seed39, group51_seed40, group51_seed41, group51_seed42, group51_seed43, group51_seed44, group51_seed45, group51_seed46, group51_seed47, group51_seed48, group51_seed49, group51_seed50, group51_seed51, group51_seed52, group51_seed53, group51_seed54, group51_seed55, group51_seed56, group51_seed57, group51_seed58, group51_seed59, group51_seed60, group51_seed61, group51_seed62, group51_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
