module
import Lean
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part01Segment012


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group62_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, none, some w549, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w6902, none, some w6136,
  some w80, some w7987, none, none, some w613, some w121, some w15, some w1845, none, some w6135, some w85, some w88,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w284, some w13133, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w11037, none, none,
  none, some w149, none, none, none, some w2165, none, none, none, none, none, some w312,
  none, none, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group62_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 0, 591146538610,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27182860065, 0, 36830537505,
  40926266145, 45420472097, 0, 0, 15442793490, 18630611730, 23211909906, 27793175570, 0,
  36827321970, 40926266130, 45507564562, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650981, 41393661797, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663331649, 0, 0, 0, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group62_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632780335, group62_pathWords0, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group62_pathWords0.checked 17902632780335 = true from checked_of_cells (cells := group62_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, some w4160,
  some w1299, some w4828, none, none, some w613, some w121, some w15, some w4993, none, some w3842, some w124, some w88,
  none, none, none, some w2742, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w895, some w27926, some w6502, some w29765, none, none, none, none,
  none, some w400, some w86, some w284, none, some w5585, none, none, none, none, none, none,
  some w479, some w90, some w774, some w15407, none, none, none, none, none, none, none, some w662,
  some w113, some w795, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14463, none, none, some w312,
  none, none, none, some w1641, none, none, none, none, none, some w23816, none, none,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group62_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 36828570945,
  41391973697, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 0,
  36946663026, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32373940564, 36828570900, 41391973652, 45418505492, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 0, 43914830149, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 43914830166, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 965174546, 0, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  1695709331, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group62_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632780367, group62_pathWords1, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group62_pathWords1.checked 17902632780367 = true from checked_of_cells (cells := group62_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, none, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  none, some w6207, none, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5619, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1690, some w4359,
  some w79, some w41, none, none, some w436, some w121, some w15, some w6907, some w1413, some w3842, none, some w6523,
  none, none, none, some w9203, none, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w156, some w22, some w895, some w27921, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w284, none, none, none, none, none, none, none, none,
  some w479, some w23, some w8582, some w15407, none, none, none, none, none, none, none, some w6138,
  some w35, some w187, none, none, none, none, none, none, none, none, some w6500, some w29762,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, some w14442, none, some w2525,
  none, some w149, none, none, none, none, none, none, none, some w2959, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426
]
private def group62_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  0, 591146608420, 0, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32373941329, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373937474,
  36946663026, 0, 43914847506, 0, 0, 0, 17739184275, 0, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373940564, 36827391780, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390785142, 43914830166, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 45417316984,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 597194321, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260
]⟩

private def group62_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632780375, group62_pathWords2, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group62_pathWords2.checked 17902632780375 = true from checked_of_cells (cells := group62_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, none, some w600, none, some w549, none, some w579, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w97, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w2493, some w1572, some w4160,
  some w1299, some w5863, none, none, some w613, some w121, some w15, some w5811, some w1270, some w6135, some w124, some w88,
  none, none, none, some w4984, some w767, some w3654, none, none, some w123, some w176, none, none,
  none, none, some w656, some w82, some w352, some w1285, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w284, none, some w5585, none, none, none, none, none, none,
  some w159, some w90, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w113, some w795, none, none, none, none, none, none, none, none, some w6154, some w29759,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, some w7820, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w25241, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12650
]
private def group62_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591146415700, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27153439281, 32373941569, 36828570945,
  41391973697, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32373937234,
  36827321970, 40926265650, 45507564562, 0, 0, 0, 17487526035, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32373936724, 36827199060, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946650981, 0, 43914830149, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 45417255544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 2744677970, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2744676950, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736018040
]⟩

private def group62_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632780431, group62_pathWords3, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group62_pathWords3.checked 17902632780431 = true from checked_of_cells (cells := group62_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w477, none, some w549, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w116, some w14, some w1688, none, some w1575,
  some w1299, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w6135, some w124, some w142,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w27931, some w684, some w29775, none, none, none, none,
  none, some w773, some w86, some w284, none, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, some w795, none, none, none, none, none, none, none, none, some w3851, some w29771,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w3055, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10068
]
private def group62_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18630611745, 23211909921, 27173422881, 0, 36946929441,
  41391973697, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36827321970, 40926265650, 45507564306, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36831654420, 40926261780, 45421589012, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650981, 0, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 45421433464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 0, 2844205910, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740195960
]⟩

private def group62_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632780559, group62_pathWords4, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group62_pathWords4.checked 17902632780559 = true from checked_of_cells (cells := group62_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w636, none, some w549, none, some w579, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w97, none, some w15726, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, some w4160,
  some w1299, some w4828, none, none, some w613, some w121, some w15, some w4993, none, some w6135, some w124, some w88,
  none, none, none, some w14911, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w6124, some w5276, some w3544, some w7433, none, none, none, none,
  none, some w773, some w86, some w27925, some w5851, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17237, none, none,
  none, some w894, none, some w7287, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24369, none, some w14782,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7294
]
private def group62_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 0, 702637282900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 36828570945,
  41391973697, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 0,
  36827321970, 40926265650, 45507564562, 0, 0, 0, 18623920275, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366532180, 36946736660, 40921929300, 45507286612, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36828569925, 41391972677, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1097304370, 0, 0,
  0, 2271559986, 0, 2744677906, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301785620, 0, 2744676884, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838632056
]⟩

private def group62_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632781327, group62_pathWords5, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group62_pathWords5.checked 17902632781327 = true from checked_of_cells (cells := group62_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, none, none, some w117, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, none, some w15726, none, none, none, none, none, some w4, none, some w5082,
  none, some w10468, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, some w32813, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w15112, some w2123,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w12937, some w1693, none, some w456,
  none, none, none, some w14911, some w14954, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w6124, some w7376, some w3544, some w11587, none, none, none, none,
  none, some w191, some w21, some w27923, some w1709, some w1676, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w27922,
  some w5568, some w29763, none, none, none, none, none, none, none, none, some w28311, some w5288,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w3383,
  none, none, none, none, none, none, none, none, none, some w11186
]
private def group62_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 0, 702637282900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 702637544005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 726678192760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366544225, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32366486850,
  36946666818, 0, 43914847554, 0, 0, 0, 18623920275, 22583605395, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366532180, 36946667300, 40921929300, 43914846500, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827460165, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827452455, 41390855207, 45417387047, 0,
  0, 0, 0, 0, 0, 0, 0, 39483425400, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736157253
]⟩

private def group62_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632781335, group62_pathWords6, 3, [3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group62_pathWords6.checked 17902632781335 = true from checked_of_cells (cells := group62_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w8001, some w3, none, none, some w634, some w499, none, some w32631, none, none,
  some w26, some w2, some w698, some w636, some w793, some w549, none, some w579, none, none, none, none,
  some w609, some w458, none, none, none, some w8092, none, none, none, none, some w27, none,
  some w72, some w97, none, none, none, none, none, none, none, some w31, none, none,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w6562, none, none, none, none,
  none, none, none, none, none, none, some w7006, some w32810, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w26033, some w116, some w14, none, some w5546, some w1067,
  some w1299, some w13259, none, none, some w613, some w121, some w15, some w4993, some w7889, some w1273, some w124, some w88,
  none, none, none, some w1967, some w3824, some w3654, none, none, some w10270, some w93, none, none,
  none, none, some w656, some w82, some w1481, some w266, some w343, some w6522, none, none, none, none,
  none, some w773, some w86, some w284, some w1288, some w1359, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w27920,
  some w7953, some w29760, none, none, none, none, none, none, none, none, some w28309, some w7418,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group62_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 251665737025, 298089816865, 0, 0, 517983069505, 591147787585, 0,
  702637303105, 0, 0, 251665994770, 298089816850, 361107130210, 434886056050, 517982995810, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 434884807075, 0,
  0, 0, 728116909075, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 726676103800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15442535745, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  41391973697, 45507306817, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 32366478690,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18625300899, 22567876755, 27180300435,
  0, 0, 40922141715, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366470740, 36946650708, 41390601812, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650981, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36827321895, 41390724647, 45417256487, 0,
  0, 0, 0, 0, 0, 0, 0, 39481336440, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group62_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632782351, group62_pathWords7, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group62_pathWords7.checked 17902632782351 = true from checked_of_cells (cells := group62_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w549, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, some w10475, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w10104, some w130, some w116, some w14, none, some w1503, some w4160,
  some w5028, some w4828, none, none, some w613, some w121, some w15, some w4993, some w3159, some w607, some w124, some w88,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w773, some w86, some w13014, some w564, some w13222, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w11433,
  some w4373, some w10349, none, none, none, none, none, none, none, none, some w11467, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, none, none,
  none, some w7268, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24375, none, some w25531,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group62_pathWords8 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 726760952440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612860225, 15729124673, 18630611745, 23211909921, 0, 32373957953, 36828570945,
  40921949505, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36832747845, 40926126405, 45422682437, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36832624935, 41396027687, 45422559527, 0,
  0, 0, 0, 0, 0, 0, 0, 39566185080, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 0,
  0, 2302039058, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2302046740, 0, 2838917652, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group62_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632784399, group62_pathWords8, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group62_pathWords8.checked 17902632784399 = true from checked_of_cells (cells := group62_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, some w499, none, none, none, none,
  some w26, some w2, some w136, some w636, none, some w549, none, some w579, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, some w833, some w1176,
  none, some w32630, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, some w1412, some w4993, none, none, none, some w88,
  none, none, none, none, some w26451, some w3654, none, none, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w773, none, none, none, some w5585, none, none, none, none, none, none,
  none, none, none, some w29399, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23426, none, some w1840, some w312,
  none, none, none, some w2964, none, none, none, none, some w23653, some w23804, none, none,
  none, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9990, none, none, none, some w4979, none, none,
  none, none, none, none, none, none, none, some w7836
]
private def group62_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 0, 702637282405, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 22657143570, 27180374130, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 23153768595, 27180300435,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 0, 0, 0, 43914830149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43914830150, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 965174290, 0, 1450742546, 1737073426,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 1410496659,
  1678932115, 0, 0, 0, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044293, 0, 0, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205382
]⟩

private def group62_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632788495, group62_pathWords9, 2, [1, 2, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group62_pathWords9.checked 17902632788495 = true from checked_of_cells (cells := group62_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w1125, none, some w117, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w2263, none, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, some w9305,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w8543, some w1694, some w8619,
  none, none, none, none, some w1741, some w8487, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w191, some w21, some w3669, none, some w8610, none, none, none, none, none, none,
  some w222, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, none, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group62_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591147587185, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36828370545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36827522370, 41390925122, 45417456962, 0, 0, 0, 0, 22583675299, 27181283475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946670149, 0, 43914826309, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group62_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632813079, group62_pathWords10, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group62_pathWords10.checked 17902632813079 = true from checked_of_cells (cells := group62_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, some w473, none, some w579, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w2459, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1572, some w1586,
  none, some w5863, none, none, some w613, some w121, some w15, some w5811, some w1270, some w3991, some w1091, some w3859,
  none, none, none, some w4984, none, none, none, none, some w123, some w176, none, none,
  none, none, some w656, some w82, some w352, some w18672, some w5035, some w19229, none, none, none, none,
  none, some w146, some w86, none, none, some w739, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w200,
  some w113, some w795, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, none, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7782, none, none, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group62_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591152960020, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373941569, 36947060001,
  0, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32373937234,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32373936724, 36833743380, 41397146132, 45423677972, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044500, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group62_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632845967, group62_pathWords11, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group62_pathWords11.checked 17902632845967 = true from checked_of_cells (cells := group62_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, none, some w3313,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w5546, some w1067,
  some w6146, some w2765, none, none, some w613, some w121, some w15, none, some w7889, some w3991, some w1091, some w3859,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1481, some w5020, some w1239, some w6522, none, none, none, none,
  none, some w773, some w86, some w27937, some w5852, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, some w894, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w11195, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group62_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  40922932545, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366478690,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366470740, 36947059220, 40922850900, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36833730885, 41397133637, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2742427973, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group62_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632847887, group62_pathWords12, 3, [1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group62_pathWords12.checked 17902632847887 = true from checked_of_cells (cells := group62_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w473, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, some w4160,
  some w1299, some w4828, none, none, some w613, some w121, some w15, some w4993, none, some w3991, some w1091, some w3859,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w4166, none, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w19228, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group62_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 36828570945,
  41391973697, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 0,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36947042629, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45423400022, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group62_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632911375, group62_pathWords13, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group62_pathWords13.checked 17902632911375 = true from checked_of_cells (cells := group62_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, none, none, some w117, none, none,
  some w26, some w2, some w285, some w83, none, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, none,
  some w79, some w41, none, none, some w613, some w121, some w203, some w1232, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w7916, some w1948, some w10346, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w3951, some w149, none, none, none, none, none, none, none, none, some w6840, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9990
]
private def group62_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 0,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 22675038994, 27186991890, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36828170085, 41391572837, 45418104677, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417188129, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 1417188114, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044293
]⟩

private def group62_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632976927, group62_pathWords14, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group62_pathWords14.checked 17902632976927 = true from checked_of_cells (cells := group62_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, none,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, none, none, some w456,
  none, none, none, some w522, none, some w8486, none, none, some w16, some w6188, none, none,
  none, none, some w156, some w22, some w352, some w27917, some w7401, some w2218, none, none, none, none,
  none, some w146, some w21, some w2338, some w896, some w5869, none, none, none, none, none, none,
  some w159, some w23, some w8581, some w29402, none, none, none, none, none, none, none, some w5275,
  some w35, some w187, none, none, none, none, none, none, none, none, some w5281, some w29752,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, some w23345, none, some w2110,
  none, some w149, none, none, none, none, none, none, none, some w3375, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426
]
private def group62_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 17807411619, 0, 27150223779,
  0, 0, 40926265875, 45507432979, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36827190900, 41390593652, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390593142, 43914838614, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 45417124984,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 625445169, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260
]⟩

private def group62_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632977047, group62_pathWords15, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group62_pathWords15.checked 17902632977047 = true from checked_of_cells (cells := group62_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w11647, some w84, some w634, none, none, some w19889, none, none,
  some w26, some w2, some w698, some w83, some w793, none, none, some w579, none, none, none, none,
  some w8007, none, none, none, none, some w741, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, none, some w252,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w9202, some w116, some w202, some w1216, some w5546, some w1067,
  some w6147, some w4831, none, none, some w613, some w121, some w203, some w1232, some w7889, some w1273, some w124, some w88,
  none, none, none, some w1173, some w26442, some w8483, none, none, some w2895, some w93, none, none,
  none, none, some w656, some w82, some w1481, some w266, none, some w6522, none, none, none, none,
  none, some w773, some w86, some w9303, some w1288, some w1359, none, none, none, none, none, none,
  some w832, some w90, none, some w29401, none, none, none, none, none, none, none, some w6480,
  some w2024, some w7426, none, none, none, none, none, none, none, none, some w7386, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6840, none,
  none, none, none, some w9166, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10060
]
private def group62_pathWords16 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 369965500225, 434991899425, 517983069505, 0, 0,
  702637430305, 0, 0, 251665994770, 298089816850, 361107130210, 434991899410, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 0, 369925523875, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146411845, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442662945, 18630611745, 22675039009, 27186991905, 32366552385, 36946732353,
  40924176945, 45507434017, 0, 0, 15442793490, 18630611730, 22675038994, 27186991890, 32366478690,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 23120345235, 26328140195,
  0, 0, 40924176915, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366470740, 36946650708, 0, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36827195205, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914838310, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 41390597447, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417188114, 0,
  0, 0, 0, 2744677394, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735892293
]⟩

private def group62_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632978959, group62_pathWords16, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group62_pathWords16.checked 17902632978959 = true from checked_of_cells (cells := group62_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, none, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1313, some w188,
  some w1646, some w41, none, none, some w17, some w121, some w203, some w1232, some w254, none, some w1621, some w3692,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w2338, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w1923, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4758
]
private def group62_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 0, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32366810145, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 32373957954,
  0, 40924177170, 45507434034, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735884133
]⟩

private def group62_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632981015, group62_pathWords17, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group62_pathWords17.checked 17902632981015 = true from checked_of_cells (cells := group62_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w499, none, none, none, none,
  some w26, some w2, none, some w83, none, some w549, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w905, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w202, some w1216, none, some w4160,
  some w1299, some w4828, none, none, some w613, some w121, some w203, some w1232, none, some w6135, some w124, some w88,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w1692, some w1948, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, some w9166, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10082
]
private def group62_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 22675039009, 27186991905, 0, 36828570945,
  41391973697, 45418505537, 0, 0, 15442793490, 18630611730, 22675038994, 27186991890, 0,
  36827321970, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650949, 41391572837, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 2744677394, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838631544
]⟩

private def group62_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633042447, group62_pathWords18, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group62_pathWords18.checked 17902633042447 = true from checked_of_cells (cells := group62_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w6544, none, none, none, some w117, none, none,
  some w26, some w2, some w285, some w5886, none, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, some w116, some w14, some w302, none, none,
  none, none, none, none, none, some w121, some w15, some w303, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w656, some w18289, none, none, none, none, none, none, none, none,
  none, some w773, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7759, none, some w4116,
  some w1106, some w2425, none, none, none, none, none, none, none, some w7768, some w1840, some w8392,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23762, some w7782, none, none, none, none,
  none, none, none, none, none, some w9990
]
private def group62_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435815068225, 0, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 18630611745, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 0, 18630611730, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880980,
  27238412820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716529, 0, 1165529889, 1450742561, 1702400801, 0,
  0, 0, 0, 0, 0, 0, 1165529874, 1450742546, 1702400786,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468609044, 1737044500, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044293
]⟩

private def group62_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633239071, group62_pathWords19, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group62_pathWords19.checked 17902633239071 = true from checked_of_cells (cells := group62_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, none, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w303, none, none, none, some w456,
  none, none, none, some w10115, some w319, some w8484, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, some w1481, some w266, some w10289, some w29405, none, none, none, none,
  none, some w191, some w21, some w6483, none, some w2989, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w29404, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  some w1106, some w2425, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14529, some w2426, none, none, none, none,
  none, none, none, none, none, some w3511
]
private def group62_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 0, 43914847554, 0, 0, 0, 17823140259, 22588918179, 26379520419,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 32366470740, 36946650708, 41390597972, 43914843684, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650741, 0, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43914843174, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 1450742561, 1702400801, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468608804, 1737044260, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549
]⟩

private def group62_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633241111, group62_pathWords20, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group62_pathWords20.checked 17902633241111 = true from checked_of_cells (cells := group62_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w1313, some w188,
  some w6948, some w4185, none, none, some w17, some w121, some w15, some w303, some w254, some w6934, none, some w4627,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w6148, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w7269, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14632, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group62_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 32366810145, 36946990113,
  41396163617, 45507502881, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 32373957954,
  36946998594, 0, 45507502866, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2302039073, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2270437686, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group62_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633243159, group62_pathWords21, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group62_pathWords21.checked 17902633243159 = true from checked_of_cells (cells := group62_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, none, none, some w117, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2913,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, some w32804, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w25787, none, some w26227, some w1319, some w26641, none, none,
  none, none, none, none, none, some w18125, some w1412, some w18259, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, some w1970, none, none, none, none, none, none, none, none,
  none, some w191, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7759, none, some w4116,
  some w1106, some w2425, none, none, none, none, none, none, none, some w7768, some w1840, some w8392,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14529, some w2426, none, none, none, none,
  none, none, none, none, none, some w3511
]
private def group62_pathWords22 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 0, 0,
  702637560865, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 726673941880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9770076465, 0, 18882269985, 22657143585, 26935333665, 0, 0,
  0, 0, 0, 0, 0, 18882269970, 22657143570, 26935333650, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716529, 0, 1165529889, 1450742561, 1702400801, 0,
  0, 0, 0, 0, 0, 0, 1165529874, 1450742546, 1702400786,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468608804, 1737044260, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549
]⟩

private def group62_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633247255, group62_pathWords22, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group62_pathWords22.checked 17902633247255 = true from checked_of_cells (cells := group62_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w302, none, some w4160,
  some w1299, some w4828, none, none, some w613, some w121, some w15, some w303, none, some w5558, some w124, some w88,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w18289, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w284, none, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w1552,
  some w113, some w795, none, none, none, none, none, none, none, none, some w1745, some w19220,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8392,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group62_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27238441761, 0, 36828570945,
  41391973697, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27238441746, 0,
  36946658674, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27238412820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650981, 0, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 45418104184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1702400786,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group62_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633304591, group62_pathWords23, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group62_pathWords23.checked 17902633304591 = true from checked_of_cells (cells := group62_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w143, none, some w443, some w117, none, none,
  some w26, some w2, some w285, none, some w624, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  some w4205, some w19928, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w79, some w41, none, none, some w613, some w121, some w15, some w1035, some w5003, none, some w124, some w88,
  none, none, none, none, none, some w755, some w3530, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1345, some w326, none, none, none, none,
  none, some w773, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w832, some w90, some w7406, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5490, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group62_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 0, 662272697665,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 726675916645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 31763544450,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41390712950, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371074, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group62_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636909087, group62_pathWords24, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group62_pathWords24.checked 17902636909087 = true from checked_of_cells (cells := group62_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w624, none, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  some w5086, some w32822, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w121, some w15, none, none, none, some w85, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w656, none, none, none, some w1345, some w326, none, none, none, none,
  none, none, none, none, some w282, some w1603, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, some w1840, none,
  none, none, some w398, some w10067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, some w17607, some w14780, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group62_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508216715650, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 726723102565, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611730, 23211909906, 0, 0,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880980,
  0, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 1450742546, 0,
  0, 0, 2557891602, 2739234690, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 2467465061, 2744656197, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group62_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636909103, group62_pathWords25, 2, [1, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group62_pathWords25.checked 17902636909103 = true from checked_of_cells (cells := group62_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w624, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  none, none, some w3006, some w13481, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, none, none, none, none,
  some w3672, some w1204, none, none, none, some w121, none, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15263, some w4822, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, some w14442, none, some w1281,
  none, none, none, none, some w24560, some w2664, none, none, none, some w2959, none, none,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group62_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662272697620, 726697207060, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 0, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 0, 18630611730, 0, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 39502439700, 43797406996, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 597194321, 0, 1164411441, 0, 0, 0,
  0, 2468902481, 2844222785, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group62_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636909135, group62_pathWords26, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group62_pathWords26.checked 17902636909135 = true from checked_of_cells (cells := group62_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, none, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, none, some w2920, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, some w15745,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w79, some w41, none, none, some w436, some w121, some w15, some w6907, some w1413, none, some w4613, some w6523,
  none, none, none, some w9203, none, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w156, some w22, some w27189, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w479, some w23, some w15262, some w6172, none, none, none, none, none, none, none, some w662,
  some w35, some w15406, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w17817, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w17815,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17816
]
private def group62_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 0, 662252714020, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 726677071990, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373937474,
  0, 41390794626, 43914847506, 0, 0, 0, 17739184275, 0, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27793174820, 31760554020, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 39482304630, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43914499431, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2744656977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2744656212, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2744656214
]⟩

private def group62_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636909143, group62_pathWords27, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group62_pathWords27.checked 17902636909143 = true from checked_of_cells (cells := group62_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, some w600, some w624, none, some w527, some w579, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w109,
  some w4846, none, some w62, some w3888, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w5353, some w32809,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, none, none, some w6114, none, none,
  some w3672, some w5863, none, none, none, none, none, some w5811, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w28308, some w5043, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, none,
  none, some w149, none, none, some w10040, some w1119, none, none, none, none, none, some w312,
  none, none, some w398, some w7820, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group62_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 0, 662249698900, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662251579510, 726676088950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 0, 0, 27792713025, 0, 0,
  39502439745, 43914847521, 0, 0, 0, 0, 0, 27792708690, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 39481321590, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 0, 0, 1737073441, 0,
  0, 2557891121, 2844222753, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2744677970, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group62_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636909199, group62_pathWords28, 2, [0, 1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group62_pathWords28.checked 17902636909199 = true from checked_of_cells (cells := group62_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, some w477, some w624, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w4036, some w32825,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w2252, some w4341, none,
  some w1905, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, none, some w124, some w142,
  none, none, none, none, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w27195, none, some w684, some w4824, none, none, none, none,
  none, some w773, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w832, some w90, some w28323, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w1389, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w1615, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group62_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 726742935670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27793175873, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31763038740, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39548168310, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891346, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group62_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636909327, group62_pathWords29, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group62_pathWords29.checked 17902636909327 = true from checked_of_cells (cells := group62_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, some w730, none, some w624, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  some w3005, some w19934, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w1224, some w5003, none, some w124, some w88,
  none, none, none, some w2534, some w5242, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w6124, some w1109, some w4816, some w19225, none, none, none, none,
  none, some w773, some w86, none, some w18813, some w5290, none, none, none, none, none, none,
  some w832, some w90, none, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, some w398, some w7287, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17607, some w14780, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group62_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 726697206085, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 31763544450,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366532180, 36946712148, 41392043540, 45418575380, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39502438725, 43797406021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 2557891602, 2744677906, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2467465061, 2744656197, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group62_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636910095, group62_pathWords30, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group62_pathWords30.checked 17902636910095 = true from checked_of_cells (cells := group62_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w143, none, none, some w117, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, some w659, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w10468, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, some w32814, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, some w5815, none, some w5569, some w11587, none, none, none, none,
  none, none, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, some w515, none, some w8428, some w3383,
  none, none, none, none, none, none, some w3378, none, some w4317, some w25234, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w25235, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group62_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 702637544005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 726678192775, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 31696001060, 0, 41390864420, 43914846500, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 2023371044, 0, 2557874980, 2844221732, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 2557874757, 2744656229, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2744656231,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group62_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636910103, group62_pathWords31, 2, [3, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group62_pathWords31.checked 17902636910103 = true from checked_of_cells (cells := group62_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, some w3011, none, none,
  some w26, some w2, some w698, none, some w793, none, some w527, some w579, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w31, some w4638, none,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5354, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w6092, some w116, some w14, none, some w5546, some w1067,
  some w3672, some w29391, none, none, some w613, some w121, some w15, some w1224, some w7889, some w1273, some w124, some w88,
  none, none, none, some w1173, some w3824, some w755, some w3530, none, some w123, some w5872, none, none,
  none, none, some w656, some w82, some w5538, some w266, some w1345, some w6522, none, none, none, none,
  none, some w773, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w832, some w90, none, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w5849, some w29761,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w8422, some w936, none, none, none, none, none, none,
  none, none, some w24544, some w17771, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group62_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15728796993, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  39502439745, 43914519873, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 32366478690,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567876755, 27180304803,
  31763540115, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23211880980,
  27793175060, 31717958420, 36946650708, 39479440980, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 45417256488,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 2468431207, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583528,
  2736018984, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group62_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636911119, group62_pathWords32, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group62_pathWords32.checked 17902636911119 = true from checked_of_cells (cells := group62_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w422, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w116, some w14, none, some w1503, none,
  some w3672, some w5594, none, none, some w613, some w121, some w15, some w1224, some w3159, some w607, some w124, some w88,
  none, none, none, none, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w4340, none, some w4375, some w546, none, none, none, none,
  none, some w773, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  some w832, some w90, none, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w4374, some w13221,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, some w23365, none, some w9093,
  none, none, none, none, none, some w244, none, none, none, some w2959, none, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17805
]
private def group62_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18630611745, 23211909921, 0, 32373957953, 0,
  39502439745, 45502129473, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 45422559528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 680748353, 0, 1164154913, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2741469716
]⟩

private def group62_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636913167, group62_pathWords33, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group62_pathWords33.checked 17902636913167 = true from checked_of_cells (cells := group62_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, some w136, none, some w624, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, some w833, none,
  some w1101, some w6592, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w121, some w1412, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w656, none, none, none, some w1345, some w326, none, none, none, none,
  none, none, none, none, some w7389, some w2126, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7770, some w1840, none,
  none, none, some w398, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, some w10025, some w14780, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7814
]
private def group62_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611730, 22657143570, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880980,
  0, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 39479440965, 43774408261, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182307090, 1450742546, 0,
  0, 0, 2557891602, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 2468902469, 2744656197, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩

private def group62_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636917263, group62_pathWords34, 2, [1, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group62_pathWords34.checked 17902636917263 = true from checked_of_cells (cells := group62_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, some w845, some w624, none, some w527, some w579, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w62, some w13465, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, some w13480,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w5249, some w5003, none, some w124, some w88,
  none, none, none, some w11267, some w2209, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w773, some w86, some w958, some w4177, some w13220, none, none, none, none, none, none,
  some w832, some w90, some w18812, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, none, some w2383, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group62_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 702631999060, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 726697186390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544450,
  0, 40926265650, 45507564562, 0, 0, 0, 18630125715, 23204104611, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946712421, 41392042309, 45418574149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39502419030, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group62_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636941839, group62_pathWords35, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group62_pathWords35.checked 17902636941839 = true from checked_of_cells (cells := group62_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w143, some w1125, none, some w117, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w13465, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w2132, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, some w32815, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, some w9305,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w8543, some w1694, some w8619,
  none, none, none, some w11267, some w2209, some w8487, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w191, some w21, some w958, some w5570, some w8610, none, none, none, none, none, none,
  some w222, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w28312, some w3413,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, some w751, none, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14616, none, some w17820,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group62_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 508218087985, 591147587185, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 702631999060, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 726679311400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 36828370545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36827522370, 41390925122, 45417456962, 0, 0, 0, 18630125715, 23204104611, 27181283475,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946712421, 41390932549, 43914826309, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39484544040, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  2271560241, 0, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2184279636, 0, 2744676644, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group62_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636941847, group62_pathWords36, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group62_pathWords36.checked 17902636941847 = true from checked_of_cells (cells := group62_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, none, none, none, some w499, some w443, some w32621, none, none,
  some w26, some w2, none, some w636, some w624, some w549, some w527, some w579, none, none, none, none,
  none, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, none,
  none, some w97, some w62, some w659, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w5628, some w32811, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w26029, some w116, some w14, none, none, some w4160,
  some w1299, some w4828, none, none, some w613, some w121, some w15, some w4993, some w5003, some w6135, some w124, some w88,
  none, none, none, some w1419, some w767, some w3654, some w3530, none, some w8569, some w93, none, none,
  none, none, some w656, some w82, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w284, some w282, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w28310, some w8598,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group62_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 0, 0, 0, 591147787585, 662272697665,
  702632387905, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508216715650, 591146538610,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 726676105000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15437620545, 18630611745, 23211909921, 0, 0, 36828570945,
  41391973697, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 31763544450,
  36827321970, 40926265650, 45507564562, 0, 0, 0, 18630216099, 22567946659, 27180300435,
  31763540115, 0, 40843498515, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650981, 41390606181, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39481337640, 43776304936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group62_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636974607, group62_pathWords37, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group62_pathWords37.checked 17902636974607 = true from checked_of_cells (cells := group62_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, none, some w624, some w473, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w3440, some w11772, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, some w14868, some w130, some w116, some w14, none, none, some w1902,
  some w6490, some w1204, none, none, some w613, some w121, some w15, some w1224, some w5003, some w3991, some w1091, some w3859,
  none, none, none, none, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1921, some w2399, none, none, none, none,
  none, some w773, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w13073, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group62_pathWords38 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 591152960530,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 726778855720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10892043585, 15729124673, 18630611745, 23211909921, 0, 0, 36947060033,
  40839374145, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 31763544450,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39584088360, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group62_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637040143, group62_pathWords38, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group62_pathWords38.checked 17902637040143 = true from checked_of_cells (cells := group62_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, some w443, some w3011, none, none,
  some w26, some w2, some w5880, some w83, some w624, none, some w527, some w579, none, none, none, none,
  some w4398, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, some w694,
  none, some w32620, none, none, none, none, none, none, some w34, none, some w260, some w4438,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, none, none, some w1216, none, none,
  some w3672, some w1204, none, none, none, none, none, some w1232, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7388, some w5043, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w7756, none, none,
  none, some w149, none, none, some w17711, some w2664, none, none, none, none, none, some w312,
  none, none, some w398, some w9166, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group62_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 702631987045, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 0, 0, 27186991905, 0, 0,
  39502439745, 43797407041, 0, 0, 0, 0, 0, 27186991890, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 39479440470, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312769, 0, 0, 0, 1737073441, 0,
  0, 2587002689, 2844222785, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2744677394, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group62_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637171215, group62_pathWords39, 2, [0, 1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group62_pathWords39.checked 17902637171215 = true from checked_of_cells (cells := group62_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, some w8018, some w624, none, some w527, some w579, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w32619,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, none, none, none, none,
  some w3672, some w1204, none, none, none, some w121, none, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1345, some w326, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, some w23320, none, some w4116,
  none, none, none, none, some w24559, some w2664, none, none, none, some w7768, none, none,
  none, none, some w398, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group62_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 443792206210, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 702631986550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 0, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 0, 18630611730, 0, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 597194049, 0, 1165529889, 0, 0, 0,
  0, 2468902209, 2844222785, 0, 0, 0, 1165529874, 0, 0,
  0, 0, 2557891602, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group62_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637433359, group62_pathWords40, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group62_pathWords40.checked 17902637433359 = true from checked_of_cells (cells := group62_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, some w354, some w2405, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, none, some w2842, some w15752, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1572, none,
  some w1727, some w19233, none, none, some w613, some w121, some w15, some w5811, some w1270, none, some w2815, some w771,
  none, none, none, some w4984, none, none, none, none, some w123, some w176, none, none,
  none, none, some w656, some w82, some w352, none, some w15268, some w3294, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, none, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w398, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w9185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group62_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  662372242450, 726796751890, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 662372241940, 726796751380, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373941569, 0,
  41398265121, 45424796961, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32373937234,
  0, 39601984530, 43896951826, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32373936724, 0, 39601984020, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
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
  0, 2737137545
]⟩

private def group62_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641103503, group62_pathWords41, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group62_pathWords41.checked 17902641103503 = true from checked_of_cells (cells := group62_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w354, some w2405, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, none, none,
  some w3091, some w15750, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w5546, some w1067,
  some w2344, some w5875, none, none, some w613, some w121, some w15, none, some w7889, some w1273, some w2815, some w771,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1481, some w266, some w4818, some w19232, none, none, none, none,
  none, some w773, some w86, none, some w15266, some w5042, none, none, none, none, none, none,
  some w832, some w90, none, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, some w398, some w17886, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4545, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group62_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662372229445, 726796738885, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  41398265153, 45503112513, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366478690,
  36946658658, 39601984530, 43896951826, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366470740, 36946650708, 41398264340, 45424796180, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39601971525, 43896938821, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 2557891602, 2838578530, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878597, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group62_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641105423, group62_pathWords42, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group62_pathWords42.checked 17902641105423 = true from checked_of_cells (cells := group62_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w636, none, some w549, some w354, some w2405, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w2185, some w15748,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, some w4160,
  some w5024, some w4828, none, none, some w613, some w121, some w15, some w4993, none, some w6135, some w2815, some w771,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w1285, some w1766, some w1526, none, none, none, none,
  none, some w773, some w86, some w284, some w3289, some w19231, none, none, none, none, none, none,
  some w832, some w90, some w15264, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w6831, none, none,
  none, none, none, some w24205, none, some w9158, none, none, none, none, none, none,
  none, some w894, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group62_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 726796473430, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 36828570945,
  40855102785, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 0,
  36827321970, 39601984530, 43896951826, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 40853730900, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650981, 41398247749, 45424779589, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39601706070, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 596075841, 0, 0, 0, 0, 0,
  2200397121, 0, 2737268033, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group62_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641168911, group62_pathWords43, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group62_pathWords43.checked 17902641168911 = true from checked_of_cells (cells := group62_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w624, none, some w354, some w2405, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w1224, some w5003, none, some w2815, some w771,
  none, none, none, none, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1345, some w326, none, none, none, none,
  none, some w773, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w832, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w6831, none, some w295,
  none, none, none, none, some w17613, none, none, none, none, some w1498, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120
]
private def group62_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 31763544450,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 596075841, 0, 1164411681, 0, 0, 0,
  0, 2475124033, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484
]⟩

private def group62_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645297679, group62_pathWords44, 3, [0, 1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group62_pathWords44.checked 17902645297679 = true from checked_of_cells (cells := group62_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, some w32805, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w3198, some w19925,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, some w22, none, none, some w28301, some w2218, none, none, none, none,
  none, some w146, none, none, some w3065, some w734, none, none, none, none, none, none,
  none, none, some w882, some w4181, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, some w2426, none, none, some w24553, some w1198,
  none, none, none, none, none, some w9114, none, none, some w9142, some w6419, none, none,
  none, none, none, none, none, none, some w612, some w25236, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7813
]
private def group62_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 726674007940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 726673999990, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479240580, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 0, 0, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 1737044260, 0, 0, 2468702084, 2844222756, 0, 0, 0,
  0, 0, 1737044261, 0, 0, 2468644709, 2737080165, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2744664662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887497
]⟩

private def group62_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649492119, group62_pathWords45, 2, [3, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group62_pathWords45.checked 17902649492119 = true from checked_of_cells (cells := group62_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w698, none, some w131, none, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2455, none,
  some w2226, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2464, some w19926, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w116, some w14, some w245, some w1108, some w1067,
  some w11519, some w29395, none, none, some w613, some w121, some w15, some w258, some w1157, some w1273, some w124, some w88,
  none, none, none, some w1173, some w3824, none, some w11350, none, some w123, some w3298, none, none,
  none, none, some w656, some w82, some w1481, some w266, some w4609, some w6522, none, none, none, none,
  none, some w773, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w10347, none, none, none, none, none, none, none, some w870,
  some w113, some w29393, none, none, none, none, none, none, none, none, some w3165, some w19217,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10029, some w12725, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9157
]
private def group62_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508224447250, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 507363629125, 0, 662249568325, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249559175, 726674068615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18630611745, 23211909921, 27188110113, 31764026145, 36946732353,
  41391913025, 43914647073, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567876755, 0,
  31710284195, 0, 40926265635, 45504356883, 0, 0, 0, 0, 23211880980,
  27793175060, 32366470740, 36946650708, 41390598020, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 45418104950, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 43914629735, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 45417129288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554409575, 2844004967,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737198217
]⟩

private def group62_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649494031, group62_pathWords46, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group62_pathWords46.checked 17902649494031 = true from checked_of_cells (cells := group62_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, some w32806, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, some w19926, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, none, some w319, none, none, none, some w16, some w3298, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w4609, some w29753, none, none, none, none,
  none, some w191, some w21, none, some w28303, some w2989, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w3165, some w19217,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, some w24555, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w25237, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9157
]
private def group62_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 726674077765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 726674068615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 41390598020, 45417129860, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479310405, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 45417129288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 2468771909, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2744664679,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737198217
]⟩

private def group62_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649494039, group62_pathWords47, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group62_pathWords47.checked 17902649494039 = true from checked_of_cells (cells := group62_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, none, some w132, some w499, none, some w32625, none, none,
  some w26, some w2, none, some w636, some w131, some w549, none, some w579, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w32623, none, none, none, none, none, none, some w34, none, some w1513, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w7507, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w7840, some w26030, some w116, some w14, some w245, some w1108, some w4160,
  some w6145, some w4830, none, none, some w613, some w121, some w15, some w258, some w1157, some w6135, some w124, some w88,
  none, none, none, none, some w26462, some w3654, none, none, some w5025, some w93, none, none,
  none, none, some w656, some w82, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w284, some w2080, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w7387, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7816
]
private def group62_pathWords48 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 0, 508224447265, 591147787585, 0,
  702634354465, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508224447250, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 702634076005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249636950, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726674138440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186225, 15439587105, 18630611745, 23211909921, 27188110113, 31764026145, 36828570945,
  40874963505, 45504358177, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  36827321970, 40926265650, 45507564562, 0, 0, 0, 0, 23205070995, 27180300435,
  0, 0, 40874963475, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650981, 41390602309, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39479371080, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737268040
]⟩

private def group62_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649557519, group62_pathWords48, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group62_pathWords48.checked 17902649557519 = true from checked_of_cells (cells := group62_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w1513, some w10474,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w7507, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w7840, some w150, some w116, some w14, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w92, none, none,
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
private def group62_pathWords49 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 726674146390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726674138440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186225, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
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

private def group62_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649557527, group62_pathWords49, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group62_pathWords49.checked 17902649557527 = true from checked_of_cells (cells := group62_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, none, some w117, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6448, some w1216, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w6447, some w1232, some w1157, none, none, some w456,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w3951, some w9985, none, none, none, none, none, none, none, none, some w6840, some w11082,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511
]
private def group62_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23207645985, 27186991905, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23207645970, 27186991890, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417188129, 1699255073, 0,
  0, 0, 0, 0, 0, 0, 0, 1417188114, 1699255058,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549
]⟩

private def group62_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649754135, group62_pathWords50, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group62_pathWords50.checked 17902649754135 = true from checked_of_cells (cells := group62_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w131, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w245, some w1108, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w258, some w1157, none, some w124, some w88,
  none, none, none, none, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1345, some w326, none, none, none, none,
  none, some w773, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w832, some w90, some w1623, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12538, none, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group62_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41390605398, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985249841,
  0, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group62_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902653686287, group62_pathWords51, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group62_pathWords51.checked 17902653686287 = true from checked_of_cells (cells := group62_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, none, some w579, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w699, none, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w275, none,
  none, some w5863, none, none, some w613, some w121, some w15, some w5811, some w289, none, some w124, some w88,
  none, none, none, some w4984, none, none, none, none, some w123, some w176, none, none,
  none, none, some w656, some w986, some w8509, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, some w2151, some w8618, none, none, none, none, none, none, none, some w200,
  some w113, some w795, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, some w3052,
  none, none, none, some w6873, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12517, none, none, none, some w17819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group62_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508292641300, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 31768290081, 0,
  0, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27256304148, 31768261140, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41390594166, 45417126006, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1703518994,
  0, 0, 0, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703490068, 0, 0, 0, 2744668692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group62_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666269327, group62_pathWords52, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group62_pathWords52.checked 17902666269327 = true from checked_of_cells (cells := group62_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w6573, some w32820, none, none,
  some w26, some w2, some w698, none, some w793, none, some w7007, some w579, none, none, none, none,
  some w609, none, some w6989, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w757, some w7506, none, none, none, none, none, some w31, none, none,
  none, some w4210, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, some w32626, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, none, none, none, none,
  some w28319, some w2765, none, none, none, some w121, none, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7935, some w29396, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w14452, none, some w1008,
  none, none, none, none, some w11163, some w25239, none, none, none, some w2064, none, none,
  none, none, some w398, some w6873, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14690, some w17944,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group62_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662270608705,
  726695118145, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662251603810, 702637560850, 0, 0, 0, 0, 361086028195, 0, 507364346275,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249568340, 726674077780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702635315815, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 0, 0, 0, 0,
  39500350785, 43914847553, 0, 0, 0, 18630611730, 0, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 39479310420, 43914715668, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643340849, 0, 1166648097, 0, 0, 0,
  0, 2586993985, 2744669729, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 2557891602, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555781908, 2844090900, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group62_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666271247, group62_pathWords53, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group62_pathWords53.checked 17902666271247 = true from checked_of_cells (cells := group62_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w695, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2806, some w275, some w188,
  some w10259, some w41, none, none, some w17, some w121, some w15, none, some w289, none, some w3680, some w456,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, some w2550, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w2303, none, none, none, none, none, none, none, some w272,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2017, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group62_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662338819105,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 26752865313, 31768290081, 36946990113,
  39568561185, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41396176194, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 45505458468, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2587251745, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group62_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666273303, group62_pathWords54, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group62_pathWords54.checked 17902666273303 = true from checked_of_cells (cells := group62_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w579, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w2259,
  some w699, some w97, none, some w32627, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, some w121, none, some w4993, none, none, none, some w88,
  none, none, none, some w26111, none, some w26796, none, none, none, some w2682, none, none,
  none, none, none, some w986, none, none, none, some w5299, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, some w2064, none, some w3052,
  none, none, none, some w6873, none, none, none, some w9962, none, some w9987, none, none,
  none, some w5511, none, none, none, none, none, some w12517, none, none, none, some w14782,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group62_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 0, 702635471380, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 18630611730, 0, 27180374130, 0,
  0, 0, 45507564562, 0, 0, 0, 17489614995, 0, 27683739795,
  0, 0, 0, 45505475091, 0, 0, 0, 0, 0,
  27256304148, 0, 0, 0, 45505475092, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 1166648082, 0, 1703518994,
  0, 0, 0, 2744669202, 0, 0, 0, 1093110179, 0,
  1736786211, 0, 0, 0, 2844082467, 0, 0, 0, 0,
  0, 1703490068, 0, 0, 0, 2744676884, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group62_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666334735, group62_pathWords55, 2, [1, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group62_pathWords55.checked 17902666334735 = true from checked_of_cells (cells := group62_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w624, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, none, none, none, none,
  some w3672, some w1204, none, none, none, some w121, none, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1345, some w326, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w11034, none, some w1008,
  none, none, none, none, some w17710, some w2664, none, none, none, some w2064, none, none,
  none, none, some w398, some w6873, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group62_pathWords56 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 0, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 0, 18630611730, 0, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312257, 0, 1166648097, 0, 0, 0,
  0, 2587002177, 2844222785, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 2557891602, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group62_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902670463503, group62_pathWords56, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group62_pathWords56.checked 17902670463503 = true from checked_of_cells (cells := group62_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2617, some w11770, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w4608, some w13218, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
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
private def group62_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 726673950055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590038, 45417121878, 0, 0,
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
  0, 0, 0, 0, 2022909014, 0, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group62_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902683046423, group62_pathWords57, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group62_pathWords57.checked 17902683046423 = true from checked_of_cells (cells := group62_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7508, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w5546, some w1067,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w7889, some w1273, some w124, some w88,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1672, some w266, none, some w6522, none, none, none, none,
  none, some w773, some w10178, none, some w1288, some w1359, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w1576, some w11599,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  some w2427, none, none, some w4324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10003, none, none, some w14847, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group62_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 726689666695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366478690,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31819706900, 36946650708, 0, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 31819243845, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 45418104168,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  1988731666, 0, 0, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022908229, 0, 0, 2844139845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group62_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699825679, group62_pathWords58, 3, [1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group62_pathWords58.checked 17902699825679 = true from checked_of_cells (cells := group62_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w5065, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, some w32808, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w484, some w1285, some w343, some w1526, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w29397, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7263, some w6062, some w6859, some w25240,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w12734, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group62_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 490790754865, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 726674146900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31819706660, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 43914777639, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1988702500, 2301785684, 2467460692, 2744674084, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2844152871,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group62_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699889175, group62_pathWords59, 2, [3, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group62_pathWords59.checked 17902699889175 = true from checked_of_cells (cells := group62_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4196, some w107, some w4037, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w27080, some w1324,
  some w418, some w1469, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w751, some w6408, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12562, some w8427, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group62_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 496765391905, 591152960545, 662356513825,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 31029875745, 36833743905,
  41397146657, 45423678497, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2271560241, 2474005537, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2253660471, 2556772919, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group62_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699954711, group62_pathWords60, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group62_pathWords60.checked 17902699954711 = true from checked_of_cells (cells := group62_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, none, none, none, none, some w117, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, some w32803,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w2616, some w32802, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w13217, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, some w7795, some w3647, some w8448, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group62_pathWords61 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 0, 0, 0, 0,
  702637560865, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 726673938310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 726673938280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 45417121142, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 2301699159, 2586911831, 2838570071,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group62_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902700347927, group62_pathWords61, 2, [5, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group62_pathWords61.checked 17902700347927 = true from checked_of_cells (cells := group62_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w624, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, none, none, none, none,
  some w3672, some w1204, none, none, none, some w121, none, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1345, some w326, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w23319, none, some w4533,
  none, none, none, none, some w24557, some w2664, none, none, none, some w14485, none, none,
  none, none, some w398, some w4324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group62_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 0, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 0, 18630611730, 0, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 597189953, 0, 1164481313, 0, 0, 0,
  0, 2468898113, 2844222785, 0, 0, 0, 1164481298, 0, 0,
  0, 0, 2557891602, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group62_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704017935, group62_pathWords62, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group62_pathWords62.checked 17902704017935 = true from checked_of_cells (cells := group62_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group62_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w148, none, some w117, none, none,
  some w26, some w2, some w285, none, none, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w6580, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w820, some w2122,
  some w79, some w41, none, none, some w613, some w121, some w15, some w1035, some w1312, some w4158, some w124, some w88,
  none, none, none, some w134, some w6449, none, some w1166, some w2976, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w474, none, none, none, none,
  none, some w773, some w86, none, none, some w588, none, none, none, none, none, none,
  some w832, some w90, none, some w9376, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, none,
  none, none, none, none, none, some w2664, none, none, none, none, none, none,
  none, none, none, some w1760
]
private def group62_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 31763544722,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 0,
  31763540387, 36344959635, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43776120950, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 0, 0, 0, 0,
  0, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222786
]⟩

private def group62_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169585695, group62_pathWords63, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group62_pathWords63.checked 17903169585695 = true from checked_of_cells (cells := group62_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch14 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group62_seed0, group62_seed1, group62_seed2, group62_seed3, group62_seed4, group62_seed5, group62_seed6, group62_seed7, group62_seed8, group62_seed9, group62_seed10, group62_seed11, group62_seed12, group62_seed13, group62_seed14, group62_seed15, group62_seed16, group62_seed17, group62_seed18, group62_seed19, group62_seed20, group62_seed21, group62_seed22, group62_seed23, group62_seed24, group62_seed25, group62_seed26, group62_seed27, group62_seed28, group62_seed29, group62_seed30, group62_seed31, group62_seed32, group62_seed33, group62_seed34, group62_seed35, group62_seed36, group62_seed37, group62_seed38, group62_seed39, group62_seed40, group62_seed41, group62_seed42, group62_seed43, group62_seed44, group62_seed45, group62_seed46, group62_seed47, group62_seed48, group62_seed49, group62_seed50, group62_seed51, group62_seed52, group62_seed53, group62_seed54, group62_seed55, group62_seed56, group62_seed57, group62_seed58, group62_seed59, group62_seed60, group62_seed61, group62_seed62, group62_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group63_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w148, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w3433, none, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8496, some w820, some w2122,
  some w79, some w41, none, none, some w436, some w121, some w15, some w6907, some w1413, some w2753, none, some w6523,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w156, some w22, some w6117, some w27764, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, some w588, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, some w187, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w751, none, some w12681, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group63_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 581516372260, 0, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792712785, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373937474,
  36344773266, 0, 43914847506, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27793174820, 31760558372, 36344772900, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271560241, 0, 2744677969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group63_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169585751, group63_pathWords0, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group63_pathWords0.checked 17903169585751 = true from checked_of_cells (cells := group63_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w600, none, some w453, none, some w579, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  none, some w3434, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w4208,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, some w121, none, none, none, some w4158, none, some w88,
  none, none, none, some w134, none, none, none, some w2976, none, some w176, none, none,
  none, none, none, none, none, some w15179, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1368,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, some w2959, none, none,
  none, some w894, none, some w7820, none, none, none, some w6384, none, none, none, some w1295,
  none, some w4558, none, none, none, none, none, none, none, some w3379, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group63_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517812500, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 18630611730, 0, 0, 0,
  36344959890, 0, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  0, 36344959635, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 36344861460, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 1164413234, 0, 0,
  0, 2271559986, 0, 2744677970, 0, 0, 0, 1164413219, 0,
  0, 0, 2271559971, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group63_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169585807, group63_pathWords1, 2, [1, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group63_pathWords1.checked 17903169585807 = true from checked_of_cells (cells := group63_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w4158, some w124, some w142,
  none, none, none, some w134, none, some w3152, some w1166, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w3060, some w11414, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, none, none, some w588, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, none, none,
  none, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group63_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36344959890, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31763540387, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31763108372, 36344926740, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 0,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group63_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169585935, group63_pathWords2, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group63_pathWords2.checked 17903169585935 = true from checked_of_cells (cells := group63_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, none, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, none, none,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w1312, some w4158, some w124, some w88,
  none, none, none, some w134, some w2666, none, some w1166, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w6124, some w1109, none, some w4382, none, none, none, none,
  none, some w773, some w86, none, none, some w15408, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17237, some w1840, none,
  none, none, none, some w7287, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, none, some w25243,
  none, none, none, none, none, none, none, none, none, some w6434
]
private def group63_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 0, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 31763544722,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0,
  31763540387, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366532180, 36946712148, 0, 43798525460, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43914846533, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1097304370, 1450742546, 0,
  0, 0, 0, 2744677906, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 0, 2744677908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221765
]⟩

private def group63_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169586703, group63_pathWords3, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group63_pathWords3.checked 17903169586703 = true from checked_of_cells (cells := group63_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w148, none, some w117, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, none, some w4410,
  none, some w10468, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w12937, some w1693, none, some w456,
  none, none, none, some w134, some w6893, none, some w7352, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w6124, some w8530, none, some w11587, none, none, none, none,
  none, some w191, some w21, some w27722, some w1709, some w1676, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9994, some w751, none, some w17887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w351, none, none, none, none, none, none,
  none, none, none, some w7294
]
private def group63_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 702637544005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32366486850,
  36946666818, 0, 43914847554, 0, 0, 0, 18630611475, 22592124435, 0,
  32365630995, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366532180, 36340738340, 0, 43914846500, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36340732485, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985227057,
  2271560241, 0, 2838644065, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838632056
]⟩

private def group63_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169586711, group63_pathWords4, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group63_pathWords4.checked 17903169586711 = true from checked_of_cells (cells := group63_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w464, none, none,
  some w26, some w2, some w698, none, some w793, some w453, none, some w579, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w135, none, none, none, none, none, some w31, none, some w5074,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w6581, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, some w5546, some w1067,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w7889, some w1273, some w124, some w88,
  none, none, none, some w134, some w3824, none, some w7353, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1481, some w8531, none, some w6522, none, none, none, none,
  none, some w773, some w86, some w27736, some w1288, some w1359, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12536, some w894, none, some w17886, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w936, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group63_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366478690,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22567876755, 0,
  32365761555, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366470740, 36342178580, 0, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36342149445, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221522, 2271559986, 0, 2838578530, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group63_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169587727, group63_pathWords5, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group63_pathWords5.checked 17903169587727 = true from checked_of_cells (cells := group63_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, some w422, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, some w3063, none,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w3159, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w2889, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w773, some w86, some w10210, some w564, some w1274, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12536, some w7268, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group63_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 32365569345, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  32365430115, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36343193925, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221522, 2302039058, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group63_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169589775, group63_pathWords6, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group63_pathWords6.checked 17903169589775 = true from checked_of_cells (cells := group63_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, some w871, none, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group63_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group63_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169593879, group63_pathWords7, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group63_pathWords7.checked 17903169593879 = true from checked_of_cells (cells := group63_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w11315, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w8543, some w1694, some w8619,
  none, none, none, some w134, some w1741, some w5532, none, some w4594, some w16, some w4827, none, none,
  none, none, some w156, some w22, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w191, some w21, some w5263, none, some w8610, none, none, none, none, none, none,
  some w222, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, none, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group63_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181422705, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36827522370, 41390925122, 45417456962, 0, 0, 0, 18630611475, 22583675299, 27181811475,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36259402309, 0, 43914826309, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group63_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169618455, group63_pathWords8, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group63_pathWords8.checked 17903169618455 = true from checked_of_cells (cells := group63_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w579, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w6885, some w116, some w14, none, none, some w4160,
  some w1299, some w4828, none, none, some w613, some w121, some w15, some w4993, some w1312, some w6135, some w124, some w88,
  none, none, none, some w134, some w767, some w3654, some w1166, some w5018, some w123, some w5590, none, none,
  none, none, some w656, some w82, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w6476, none, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group63_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15722833217, 18630611745, 23211909921, 0, 0, 36828570945,
  41391973697, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 31763544722,
  36827321970, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22567946659, 27180300435,
  31763540387, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36282446149, 0, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group63_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169651215, group63_pathWords9, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group63_pathWords9.checked 17903169651215 = true from checked_of_cells (cells := group63_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w202, some w1216, none, none,
  none, some w2765, none, none, some w613, some w121, some w203, some w1232, some w1312, some w4158, some w124, some w88,
  none, none, none, some w134, some w7857, some w1311, some w1166, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w474, none, none, none, none,
  none, some w773, some w86, some w7916, some w1948, some w2217, none, none, none, none, none, none,
  some w832, some w90, none, some w2082, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, none, none,
  none, some w894, none, some w9166, none, none, none, none, none, none, none, some w1295,
  none, some w8463, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10082
]
private def group63_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 22675039009, 27186991905, 0, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 22675038994, 27186991890, 31763544722,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23207160227, 27186991635,
  31763540387, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36828170085, 41391572837, 43774478149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 0, 0,
  0, 2271559986, 0, 2744677394, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844213539, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838631544
]⟩

private def group63_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169847823, group63_pathWords10, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group63_pathWords10.checked 17903169847823 = true from checked_of_cells (cells := group63_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, some w148, some w1561, some w117, none, none,
  none, some w2, none, none, none, none, some w1396, some w6593, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w7018, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w4570, some w820, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, some w8566, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w6143, some w1009, none, none, none, none,
  none, some w191, some w21, none, some w1057, some w7986, none, none, none, none, none, none,
  some w222, some w23, none, some w11585, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11040, none,
  none, none, some w9994, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14580
]
private def group63_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 581519448625, 662268372865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 726680429890, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 702631003495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181427073, 31763634737, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 39485662530, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41391589221, 45418121061, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914437718, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409281, 0, 0, 0, 1985227057,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985227171
]⟩

private def group63_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903171682839, group63_pathWords11, 3, [0, 2, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group63_pathWords11.checked 17903171682839 = true from checked_of_cells (cells := group63_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w624, some w453, some w527, some w579, none, none, none, none,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w12771, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w1224, some w5003, some w4158, some w124, some w88,
  none, none, none, some w134, none, some w755, some w3530, some w2976, some w3998, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1345, some w326, none, none, none, none,
  none, some w773, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w832, some w90, none, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  none, none, none, none, some w24542, none, none, none, none, some w2959, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120
]
private def group63_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519358610,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15343248705, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 31763544450,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27180304803,
  31763540115, 36344959635, 39333549075, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0,
  0, 2458346817, 0, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484
]⟩

private def group63_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903173779983, group63_pathWords12, 3, [0, 1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group63_pathWords12.checked 17903173779983 = true from checked_of_cells (cells := group63_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, some w464, none, none,
  some w26, some w2, some w4399, none, some w131, some w453, none, some w579, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, some w245, some w1108, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w258, some w1157, some w4158, some w124, some w88,
  none, none, none, some w134, some w14977, some w5535, some w1742, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w474, none, none, none, none,
  none, some w773, some w86, none, some w6936, some w1542, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w3412, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6847, none, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group63_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211545235, 27787340195,
  31764025875, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39494911845, 43789879141, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985251617,
  0, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group63_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903186362895, group63_pathWords13, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group63_pathWords13.checked 17903186362895 = true from checked_of_cells (cells := group63_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w6195, none, some w453, none, some w579, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, some w275, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w26867, some w289, some w4158, some w124, some w88,
  none, none, none, some w134, none, some w26866, some w1166, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w986, some w8509, none, none, some w474, none, none, none, none,
  none, some w773, some w86, none, none, some w588, none, none, none, none, none, none,
  some w832, some w90, some w11466, some w2081, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, some w894, none, some w6873, none, none, none, none, none, none, none, some w1295,
  none, some w5511, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14808
]
private def group63_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444617276050, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 31768290081, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27788579730, 31768290066,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27788579475,
  31763540387, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27256304148, 31768261140, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39494899830, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 2271559986, 0, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838631512
]⟩

private def group63_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903203140111, group63_pathWords14, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group63_pathWords14.checked 17903203140111 = true from checked_of_cells (cells := group63_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w10183, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w191, some w1974, none, none, some w588, none, none, none, none, none, none,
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
private def group63_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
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
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 0, 43774478181, 0, 0, 0,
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

private def group63_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903236694551, group63_pathWords15, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group63_pathWords15.checked 17903236694551 = true from checked_of_cells (cells := group63_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, none, some w70, none, some w11, none, none,
  some w26, some w2, some w285, some w600, none, some w69, none, some w50, none, none, none, some w476,
  none, none, none, some w5076, none, some w0, none, none, none, none, some w27, some w109,
  none, some w2558, none, some w580, none, none, none, none, none, some w2997, none, none,
  none, some w825, none, none, none, none, none, none, some w3307, none, none, some w2848,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, some w4212, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w5536, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w328, some w903, some w124, some w88,
  none, none, none, some w3651, some w280, some w4778, some w18426, some w6477, some w16, some w176, none, none,
  none, none, some w201, some w82, some w352, some w5825, some w1116, some w920, none, none, none, none,
  none, some w146, some w5261, none, none, some w3172, none, none, none, none, none, none,
  some w159, some w5836, none, some w1770, none, none, none, none, none, none, none, some w200,
  some w6499, some w15452, none, none, none, none, none, none, none, none, some w234, some w7427,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group63_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581517265315, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517261460, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27792790065, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  31761451427, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36344838804, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 45433955687, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group63_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706456735, group63_pathWords16, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group63_pathWords16.checked 17903706456735 = true from checked_of_cells (cells := group63_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w8087, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4988, some w1156, some w448, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, none, some w2175, none, none, none, none,
  none, some w26886, none, none, none, some w1168, none, none, none, none, none, none,
  none, none, none, some w918, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6388,
  some w3645, some w5210, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w472, none, none, none, some w1198,
  none, none, none, none, none, some w23895, none, none, none, some w5504, none, none,
  none, none, none, none, none, none, none, some w25549
]
private def group63_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726974748280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19737760305, 23211885345, 27793175585, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507564084, 0, 0, 0, 0,
  0, 27792781605, 0, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610017, 1450742817, 1737048865, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 1737048869, 0, 0, 0, 2739504997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2839745110
]⟩

private def group63_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706456759, group63_pathWords17, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords17.checked 17903706456759 = true from checked_of_cells (cells := group63_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w70, none, some w11, none, none,
  none, some w2, none, some w661, none, some w69, none, some w13447, none, none, none, some w1026,
  none, none, none, some w13369, none, some w0, none, none, none, none, some w7, some w2832,
  none, some w2558, none, some w667, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w32488,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w15754, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w213, some w4988, none, none, none, some w1818,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3651, none, none, none, some w6477, none, some w176, none, none,
  none, none, none, none, none, some w18618, none, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w15454,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w6388,
  none, none, none, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14502, none, none, none, some w1223,
  none, some w2166, none, none, none, none, none, none, none, some w5215, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group63_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581519909650,
  0, 700438776130, 0, 0, 0, 283826948515, 0, 0, 0,
  581516282275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  0, 581517261460, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700434389110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726960002680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124641, 19737760305, 0, 0, 0, 36344994353,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 19737760275, 0, 0,
  0, 36344842659, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 36344773268, 0, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45434885752,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1233610017, 0, 0, 0,
  2271560241, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1233610003, 0,
  0, 0, 2271560211, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 2271548196, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group63_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706456791, group63_pathWords18, 2, [0, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords18.checked 17903706456791 = true from checked_of_cells (cells := group63_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w70, none, some w2776, none, none,
  some w26, some w2, some w285, some w477, none, some w69, none, some w7017, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1665, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w320, some w1818,
  some w79, some w141, none, none, some w14881, some w2879, some w15, some w3271, some w328, some w903, some w124, some w142,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w1276, none, none, none, none,
  none, some w3394, some w86, none, none, some w3172, none, none, none, none, none, none,
  some w3835, some w90, none, some w1770, none, none, none, none, none, none, none, some w3667,
  some w113, some w3415, none, none, none, none, none, none, none, none, some w4169, some w11603,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group63_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 581519909650,
  0, 701530412050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 31764095777, 36344994353,
  40926265905, 45507564321, 0, 0, 14335644690, 19737760530, 23211909906, 27792790290, 31764095762,
  36344994354, 40926265650, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792777525, 32373940549, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32367579990, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41391572327, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45433968248,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group63_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706456863, group63_pathWords19, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group63_pathWords19.checked 17903706456863 = true from checked_of_cells (cells := group63_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w1156, some w3154, some w320, some w1818,
  some w80, some w141, none, none, some w17, some w2879, some w1174, some w3271, some w328, some w903, some w85, some w142,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w3835, some w23, none, some w918, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w6528,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9975,
  some w3645, none, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w3139,
  none, none, none, none, none, none, none, none, none, some w5504
]
private def group63_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211885345, 27792790305, 31764095777, 36344994353,
  40926266145, 45507564321, 0, 0, 15729124674, 19737760530, 23211885330, 27792790290, 31764095762,
  36344994354, 40926266130, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610033, 1450742817, 0, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2739504997
]⟩

private def group63_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706456887, group63_pathWords20, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group63_pathWords20.checked 17903706456887 = true from checked_of_cells (cells := group63_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w70, none, some w5915, none, none,
  some w26, some w2, none, some w477, none, some w69, none, some w7017, none, none, none, some w476,
  none, none, none, some w5076, none, some w56, none, none, none, none, some w27, some w3079,
  none, some w2558, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w32575,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w2804, none, none, none, some w1818,
  none, some w141, none, none, none, some w2879, none, none, none, some w903, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5825, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7427,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23347, none, some w6388,
  none, none, none, some w17574, none, some w1119, none, none, none, some w14503, none, none,
  none, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971, none, some w10070,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group63_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581519909665, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519909650,
  0, 701530412050, 0, 0, 0, 279800416675, 0, 0, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690813460,
  0, 581517261460, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701456750710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 19737760545, 0, 0, 0, 36344994353,
  0, 45507564321, 0, 0, 0, 19737760530, 0, 0, 0,
  36344994354, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36344838804, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542337, 0, 1233610017, 0, 0, 0,
  2309170497, 0, 2844222753, 0, 0, 0, 1233610034, 0, 0,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 0, 2740353172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group63_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706456975, group63_pathWords21, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords21.checked 17903706456975 = true from checked_of_cells (cells := group63_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w70, none, some w2776, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w320, some w1818,
  some w79, some w141, none, none, some w17, some w2879, some w15, some w3271, some w328, some w903, none, some w142,
  none, none, none, some w3651, some w280, some w4778, none, some w6477, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w5825, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w159, some w23, none, some w918, none, none, none, none, none, none, none, some w200,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w234, some w6528,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6388,
  none, none, none, some w2067, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group63_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 31764095777, 36344994353,
  40926265905, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764095762,
  36344994354, 0, 45507564306, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  0, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344838804, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610017, 0, 0, 0,
  2309182497, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group63_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706456983, group63_pathWords22, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group63_pathWords22.checked 17903706456983 = true from checked_of_cells (cells := group63_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w70, none, some w32534, none, none,
  some w26, some w2, some w698, none, some w793, some w69, none, some w50, none, none, none, some w1360,
  some w609, none, none, some w31373, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, some w11706, none, some w5382, none, none, none, none, none, some w31, none, some w31377,
  none, some w32533, none, none, none, none, none, none, some w34, none, none, some w8084,
  none, none, none, none, none, none, none, some w39, none, some w32532, none, none,
  none, none, none, none, none, none, some w47, some w19938, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w895, some w8554, none, some w1451, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w27946,
  none, some w29797, none, none, none, none, none, none, none, none, none, some w19238,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w6858, none, some w5514,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w25557, none, none, none, none, none, none,
  none, none, none, some w12708
]
private def group63_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 581519909665, 0,
  700725105745, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519909650,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  581466147235, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 581516278420, 0, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 0, 581468591125, 0, 700725105685, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700638861430, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700722530695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727008355960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32373940564, 36946732308, 0, 45507552020, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36848087655, 0, 45438022247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438019192,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2309169492, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2839876199,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839619192
]⟩

private def group63_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706458703, group63_pathWords23, 2, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords23.checked 17903706458703 = true from checked_of_cells (cells := group63_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, some w70, none, some w11, none, none,
  none, some w2, none, some w661, none, some w69, none, some w13447, none, none, none, some w1360,
  none, none, none, some w13369, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, some w11706, none, some w667, none, none, none, none, none, some w4, none, some w31380,
  none, some w1458, none, none, none, none, none, none, some w1955, none, none, some w8084,
  none, none, none, none, none, none, none, some w1957, none, some w32491, none, none,
  none, none, none, none, none, none, some w1958, some w19938, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, none, none, none, some w10209,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4163, none, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w19238,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17279,
  none, none, none, some w751, none, some w7295, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215, none, some w25118,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group63_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581519909650,
  0, 700438776130, 0, 0, 0, 296661518755, 0, 0, 0,
  581516282275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 581516278420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581469578005, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 700638861430, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 700438432135, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 727008355960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 0, 0, 0, 36341848625,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36946662948, 0, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438019192,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233609265, 0, 0, 0,
  2271560241, 0, 2839896625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196, 0, 2737207444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group63_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706458711, group63_pathWords24, 2, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords24.checked 17903706458711 = true from checked_of_cells (cells := group63_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, some w70, none, some w5915, none, none,
  some w26, some w2, some w698, some w600, some w793, some w69, none, some w50, none, none, none, some w476,
  some w609, none, none, some w5076, none, some w3890, none, none, none, none, some w27, some w109,
  some w72, some w2558, none, some w580, none, none, none, none, none, some w31, none, some w931,
  none, some w32486, none, none, none, none, none, none, some w4642, none, none, some w2848,
  none, none, none, none, none, none, none, some w5081, none, some w1278, none, none,
  none, none, none, none, none, none, some w5085, some w4212, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w352, some w266, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w200,
  none, some w15452, none, none, none, none, none, none, none, none, none, some w11602,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w3379, none, some w5514,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w11213, none, none, none, none, none, none,
  none, none, none, some w12708
]
private def group63_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 581519909665, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 581519909650,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  581517265315, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987860, 581517261460, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581466040645, 0, 700425205285, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32373936724, 36946650708, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 0, 45433955687, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433955960,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2271552276, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2839622247,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839619192
]⟩

private def group63_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706458767, group63_pathWords25, 2, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords25.checked 17903706458767 = true from checked_of_cells (cells := group63_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w2558, none, some w4432, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w5536, some w320, some w10209,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w3651, some w280, some w4778, some w3279, some w6477, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w266, none, some w10315, none, none, none, none,
  none, some w146, some w21, some w6929, none, some w7976, none, none, none, none, none, none,
  some w159, some w23, none, some w918, none, none, none, none, none, none, none, some w200,
  some w35, some w7969, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6388,
  some w3645, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17309, none, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group63_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27792790065, 31764095777, 36341848625,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  32367796755, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650708, 0, 43774277780, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36341786949, 0, 43795319109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774200199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610017, 1450742817, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445018260, 0, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group63_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706458775, group63_pathWords26, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group63_pathWords26.checked 17903706458775 = true from checked_of_cells (cells := group63_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, some w70, none, some w32578, none, none,
  some w26, some w2, some w698, some w477, some w793, some w69, none, some w7017, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, none, some w31372,
  none, some w800, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, some w32580, none, none,
  none, none, none, none, none, none, some w2922, some w19941, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w17990, none, none, none, none, some w320, some w1818,
  none, some w141, none, none, none, none, none, none, some w328, some w903, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w18675,
  none, some w19241, none, none, none, none, none, none, none, none, none, some w3685,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9957, none, none,
  none, none, some w10005, some w11136, none, some w7295, none, none, none, none, none, none,
  some w14600, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w12671, none, none, none, none, none, none,
  none, none, none, some w12708
]
private def group63_pathWords27 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 581519909665, 0,
  701498947105, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 581519909650,
  0, 701530412050, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581466102325, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 701524691335, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 727010322040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326983985, 0, 0, 0, 0, 31764095777, 36344994353,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 31764095762,
  36344994354, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36848210535, 0, 45438145127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643078705, 0, 0, 0, 0, 2022986529,
  2309183009, 0, 2839896625, 0, 0, 0, 0, 0, 0,
  2022986514, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2740195943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839619192
]⟩

private def group63_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706458895, group63_pathWords27, 2, [0, 1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords27.checked 17903706458895 = true from checked_of_cells (cells := group63_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w70, none, some w2776, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w19941, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17990, some w4136, some w2804, some w14, some w3154, some w320, some w10209,
  some w79, some w141, none, none, some w17, some w2879, some w15, some w3271, some w328, some w903, none, some w142,
  none, none, none, none, some w280, none, some w3279, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, some w27735, none, some w919, none, none, none, none, none, none,
  some w27351, some w23, none, some w918, none, none, none, none, none, none, none, some w18675,
  some w35, some w19241, none, none, none, none, none, none, none, none, some w28338, some w29801,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3645, none, none, some w2067, none, some w7295, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w3520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12672
]
private def group63_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727010322040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326983985, 14335644705, 19737760545, 23211909921, 27792790305, 31764095777, 36341848625,
  40926265905, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764095762,
  36344994354, 0, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  32367796755, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 36341848629, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32367784230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36848210535, 41390589287, 45438145127, 0,
  0, 0, 0, 0, 0, 0, 0, 39815554680, 45438150264,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742817, 0, 0,
  2309182497, 0, 2839896625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222005, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740201080
]⟩

private def group63_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706458903, group63_pathWords28, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group63_pathWords28.checked 17903706458903 = true from checked_of_cells (cells := group63_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, some w70, none, some w11, none, none,
  none, some w2, none, none, some w1117, some w69, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w3561, some w931,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w10464, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w320, some w10209,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, some w19081,
  none, none, none, some w2741, some w280, none, some w3279, some w27717, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3985, some w1109, none, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w29163, none, none, none, none, none, none, none, none, some w140, some w19236,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14814
]
private def group63_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 581519909650,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 581466040645, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700639955335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 31764095777, 36341848625,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 43778541890, 0, 0, 0, 17740302755, 23211885075, 0,
  32367796755, 36340648355, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946712148, 0, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43778197895, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45435000440,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839687527
]⟩

private def group63_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706459671, group63_pathWords29, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group63_pathWords29.checked 17903706459671 = true from checked_of_cells (cells := group63_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w70, none, some w11, none, none,
  some w26, some w2, some w285, none, some w422, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, some w1249, some w1444, some w188,
  some w79, some w41, none, none, some w17, some w51, some w1616, some w1035, some w1465, some w607, some w124, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6870
]
private def group63_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 27793175105, 32367797025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22708445970, 27793174850, 32367797010,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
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

private def group63_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706460703, group63_pathWords30, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group63_pathWords30.checked 17903706460703 = true from checked_of_cells (cells := group63_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w70, none, some w15724, none, none,
  some w26, some w2, none, some w600, some w422, some w69, none, some w50, none, none, none, some w476,
  none, none, none, some w5076, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, some w2558, none, some w580, none, none, none, none, none, some w31, none, some w31396,
  none, some w32594, none, none, none, none, none, none, some w34, none, none, some w2848,
  none, none, none, none, none, none, none, some w39, none, some w32586, none, none,
  none, none, none, none, none, none, some w47, some w15755, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, none, none, some w607, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3996, none, some w546, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w19234,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17280, none, none,
  none, some w12578, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25546
]
private def group63_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581519909665, 0,
  701816718625, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 581519909650,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 581517261460, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581492621605, 0, 701816717605, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701776349575, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727009277560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 0, 0,
  36946990098, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36946989588, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433894520,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1233609490, 0, 0,
  0, 2303025938, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839623288
]⟩

private def group63_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706460815, group63_pathWords31, 2, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords31.checked 17903706460815 = true from checked_of_cells (cells := group63_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w70, none, some w15724, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w15755, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17982, some w18044, some w4988, some w1597, some w5536, some w1444, some w188,
  some w79, some w41, none, none, some w17, some w51, some w1616, none, some w1465, some w903, none, some w19117,
  none, none, none, some w3651, some w280, some w4778, none, some w6477, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w5825, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w27749, some w160, some w897, none, none, none, none, none, none,
  some w18486, some w23, none, some w918, none, none, none, none, none, none, none, some w18674,
  some w35, some w19239, none, none, none, none, none, none, none, none, some w18820, some w1999,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group63_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519909665, 0,
  701816718625, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727009277560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10009212465, 14621951265, 19737760305, 22708445985, 27792790065, 32367797025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22708445970, 0, 32367797010,
  36344994354, 0, 43863544914, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  0, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36344838804, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288869, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32367780150, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36848145255, 41390589287, 45438079847, 0,
  0, 0, 0, 0, 0, 0, 0, 39814510200, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688824
]⟩

private def group63_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706460823, group63_pathWords32, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group63_pathWords32.checked 17903706460823 = true from checked_of_cells (cells := group63_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w70, none, none, none, none,
  some w26, some w2, some w698, none, some w422, some w69, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2835, some w931,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1278, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, none, some w1444, some w1818,
  none, some w13181, none, none, none, some w51, some w1616, none, some w1465, some w607, some w124, some w88,
  none, none, none, some w1173, some w6895, none, some w3279, some w12985, some w123, some w93, none, none,
  none, none, some w201, some w82, some w3401, some w266, none, some w546, none, none, none, none,
  none, some w239, some w86, some w3540, some w564, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w29325, none, none, none, none, none, none, none, none, some w337, some w11602,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, none, some w6870, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11213
]
private def group63_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 581466040645, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 0, 32367797025, 36344994353,
  0, 43795319105, 0, 0, 0, 18630613554, 22708445970, 0, 32367797010,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22708445715, 0,
  32367796755, 36341631395, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36946650708, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946977093, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43857824135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45433955960,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 0, 2741471557, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839622247
]⟩

private def group63_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706462735, group63_pathWords33, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group63_pathWords33.checked 17903706462735 = true from checked_of_cells (cells := group63_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, none, none, some w70, none, some w5635, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w4664, none, none, none, none, some w10380, some w109,
  some w1699, some w2558, none, some w4432, none, none, none, none, none, none, none, some w31408,
  none, none, none, none, none, none, none, none, some w1454, none, none, some w2848,
  none, none, none, none, none, none, none, some w1529, none, some w32440, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w340, some w14, some w5536, some w320, some w3536,
  some w13112, some w8645, none, none, some w11257, some w359, some w15, none, some w328, some w3535, none, none,
  none, none, none, some w3651, none, some w4778, some w27353, none, some w7944, some w176, none, none,
  none, none, some w11287, some w9240, some w352, some w4599, none, some w7421, none, none, none, none,
  none, some w146, some w27183, some w27755, none, none, none, none, none, none, none, none,
  some w12946, some w2759, none, some w19095, none, none, none, none, none, none, none, some w13036,
  some w2896, some w7969, none, none, none, none, none, none, none, none, some w15334, some w3292,
  none, none, none, none, none, none, none, none, none, some w15397, none, none,
  none, none, none, none, none, none, none, none, none, some w23346, none, some w6388,
  none, none, none, some w24293, none, none, none, none, none, some w3257, none, none,
  none, some w24296, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661
]
private def group63_pathWords34 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728120971825, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 352517195620, 444690797140,
  517982987620, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  0, 0, 581508411685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 700387314055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18916942625, 23211909921, 27792790065, 31764095777, 36344275745,
  40926204465, 45507560737, 0, 0, 15729124434, 18916942610, 23211909906, 0, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 19737760275, 0, 27792790035,
  32367858195, 0, 40926204435, 45507564051, 0, 0, 0, 0, 22073149284,
  27793175124, 32373936724, 36946650468, 0, 43794200724, 0, 0, 0, 0,
  0, 27793174821, 31752597797, 36344275749, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941574, 36946650438, 0, 43794077814, 0, 0,
  0, 0, 0, 0, 0, 36946728039, 41390593127, 43774200199, 0,
  0, 0, 0, 0, 0, 0, 0, 41391834744, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43794065289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627350065, 0, 1233610017, 0, 0, 0,
  2271498801, 0, 0, 0, 0, 0, 1182308914, 0, 0,
  0, 2271517234, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165652
]⟩

private def group63_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706464903, group63_pathWords34, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords34.checked 17903706464903 = true from checked_of_cells (cells := group63_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, some w70, none, some w2624, none, none,
  none, some w2, some w136, none, none, some w69, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w599, some w2804, some w14, some w3154, some w27355, some w3536,
  some w5032, some w141, none, none, some w17, some w2879, some w15, some w3271, some w27354, some w3535, some w4807, some w142,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w509, some w6528,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, some w1917, some w10005, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17381, some w24128, none, none, none, none, none,
  none, none, none, none, some w4968
]
private def group63_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 581519909665, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 15729124385, 19737760545, 23211909921, 27792790305, 32367858465, 36344275745,
  40926204705, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 32367858450,
  36344275730, 40926204690, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 1699324705, 2022986529,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737048629, 2022973749, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334
]⟩

private def group63_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706465047, group63_pathWords35, 3, [0, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group63_pathWords35.checked 17903706465047 = true from checked_of_cells (cells := group63_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, some w70, none, none, none, none,
  some w26, some w2, some w136, none, some w793, some w69, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w1244, some w931,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1278, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, none, some w14, none, some w320, some w3536,
  none, none, none, none, none, none, some w15, none, some w328, some w3535, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, some w2813, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1645,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9957, none, none,
  some w5206, none, some w12535, some w17550, none, none, none, none, none, none, some w8384, none,
  some w17416, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, some w1686, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group63_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 581466040645, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 0, 23211909921, 0, 31764095777, 36344275745,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 36946650693, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643078705, 0, 0, 1447666465, 0, 1984537377,
  2303025713, 0, 0, 0, 0, 0, 0, 1447666450, 0,
  1984537362, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group63_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706466831, group63_pathWords36, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords36.checked 17903706466831 = true from checked_of_cells (cells := group63_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w70, none, some w11, none, none,
  some w26, some w2, some w285, some w636, none, some w69, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4414,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w3094, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w1035, none, some w903, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, some w3987, none, some w929, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, some w3376,
  none, some w894, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9111, none, some w1686, none, some w4979, none, none,
  none, none, none, none, none, some w1866, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group63_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 27793174850, 0,
  36344994354, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 36273629509, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 1699324690,
  0, 2271559986, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730390341, 0, 2309169477, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group63_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706522143, group63_pathWords37, 2, [1, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords37.checked 17903706522143 = true from checked_of_cells (cells := group63_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w70, none, some w13, none, none,
  some w26, some w2, some w824, some w636, none, some w69, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4649,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w3094, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1174, some w1845, none, some w903, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, some w3987, none, some w929, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, some w11093,
  none, some w1021, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, some w1686, none, some w4979, none, none,
  none, none, none, none, none, some w1866, none, some w25551, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17897
]
private def group63_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 581519909665, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211885330, 27793175570, 0,
  36344994354, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 36273629509, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 1737048850,
  0, 2271560466, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309169477, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2839745142, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839745144
]⟩

private def group63_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706522159, group63_pathWords38, 2, [1, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords38.checked 17903706522159 = true from checked_of_cells (cells := group63_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w1156, some w448, some w320, some w5272,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w1550, some w328, some w903, some w85, some w204,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w3987, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5210, none, some w250, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17897
]
private def group63_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 23211885345, 27793175585, 31764095777, 36848431665,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27182930034, 31764095762,
  36344994354, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737048865, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839745144
]⟩

private def group63_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706522167, group63_pathWords39, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group63_pathWords39.checked 17903706522167 = true from checked_of_cells (cells := group63_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, none, some w636, none, some w69, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, some w15716, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w31315, none, some w32541,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32538, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12805, none, some w15039, none, some w903, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w407, none, some w9409, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w2903, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29798,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17281, none, some w3376,
  none, some w894, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w6858, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407, none, some w6084, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25558
]
private def group63_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 700638984340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580418879830, 0, 700742975830, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700740605080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 19737760050, 0, 27792789810, 0,
  36344994354, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36946736724, 0, 45507293524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438022264,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1233610002, 0, 1699324690,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309169492, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494, 0, 2844205398, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839876216
]⟩

private def group63_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706522191, group63_pathWords40, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords40.checked 17903706522191 = true from checked_of_cells (cells := group63_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w70, none, some w5915, none, none,
  some w26, some w2, none, some w600, none, some w69, none, some w50, none, none, none, some w476,
  none, some w458, none, some w5076, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w97, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, none, some w32485,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3651, none, some w4778, none, some w3538, none, some w176, none, none,
  none, none, none, some w82, none, some w407, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7427,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12476, none, some w17380, none, some w1295,
  none, some w4558, none, none, none, none, none, some w1569, none, some w3379, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w12709, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group63_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581519909665, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 700425204310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 19737760275, 0, 27792790035,
  0, 36848431635, 0, 45507564051, 0, 0, 0, 0, 0,
  27793175060, 0, 36946736724, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1233610019, 0,
  1737048355, 0, 2271559971, 0, 2844222755, 0, 0, 0, 0,
  0, 1737073428, 0, 2271552276, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2839622230, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group63_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706522255, group63_pathWords41, 2, [2, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords41.checked 17903706522255 = true from checked_of_cells (cells := group63_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4988, none, some w5536, none, some w5272,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w407, none, some w7421, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w5582, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6388,
  none, some w1917, none, some w5493, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w2661, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group63_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19737760305, 0, 27792790065, 0, 36848431665,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36946736724, 0, 43794200724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610017, 0, 1699324705, 0,
  2303026977, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309165652, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group63_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706522263, group63_pathWords42, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords42.checked 17903706522263 = true from checked_of_cells (cells := group63_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, none, some w477, none, some w69, none, some w7017, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w31311, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w15753, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2879, none, some w3271, none, some w903, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w407, none, some w1276, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w1195, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w19242,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14503, none, some w3376,
  none, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w4971, none, some w6075,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24377, none, some w25538, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10068
]
private def group63_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519909650,
  0, 701530412050, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580379059030, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726942307960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 19737760530, 0, 27792790290, 0,
  36344994354, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36946736724, 0, 45507564308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438145144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1233610034, 0, 1699324690,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271556116, 0, 2740351508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2302747478, 0, 2839618390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740195960
]⟩

private def group63_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706522383, group63_pathWords43, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords43.checked 17903706522383 = true from checked_of_cells (cells := group63_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w70, none, some w2776, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w320, some w1575,
  some w79, some w141, none, none, some w17, some w2879, some w15, some w3271, some w328, some w903, none, some w142,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, some w3987, none, some w5580, none, none, none, none, none, none,
  some w3835, some w27658, none, some w1195, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w19242,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w2067, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14648, none, some w8451, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25562
]
private def group63_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 31764095777, 36946929441,
  40926265905, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764095762,
  36344994354, 0, 45507564306, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 36273629509, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 32367579990, 36277166934, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45438145144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2309182497, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2302808918, 0, 2839679830, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839884408
]⟩

private def group63_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706522391, group63_pathWords44, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group63_pathWords44.checked 17903706522391 = true from checked_of_cells (cells := group63_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w32542, none, none,
  some w26, some w2, some w730, some w636, none, some w69, none, some w50, none, none, none, some w1952,
  none, some w458, none, some w19628, none, some w56, none, none, none, none, some w27, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w31, none, some w3436,
  none, some w15717, none, none, none, none, none, none, some w34, some w2309, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w10464, none, none,
  none, none, none, none, none, none, some w47, some w19943, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1540, none, none, none, some w15170, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5276, none, some w7433, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w19243,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23595, none, none,
  none, some w894, none, some w12711, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14625, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group63_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700742976865, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  580380871075, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 700640102725, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700639955335, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727013470840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 17556871730, 0, 0, 0,
  36340800050, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36946736660, 0, 45507286612, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438341752,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1233609010, 0, 0,
  0, 2271559986, 0, 2839896370, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2267223636, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group63_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706523151, group63_pathWords45, 2, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords45.checked 17903706523151 = true from checked_of_cells (cells := group63_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, some w70, none, some w11, none, none,
  none, some w2, none, none, some w1117, some w69, none, some w32496, none, none, none, some w1952,
  some w1252, none, none, some w19628, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w4, none, some w5082,
  none, some w1177, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w4202, none, some w10464, none, none,
  none, none, none, none, none, none, some w4430, some w19943, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2291, some w7376, none, some w1506, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w27947,
  none, some w29802, none, none, none, none, none, none, none, none, none, some w19243,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w14625, none, some w3383,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24381, none, some w25563, none, none, none, none, none, none,
  none, none, none, some w17896
]
private def group63_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 581519909650,
  0, 700454312050, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  580380871075, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 700639955335, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 727013470840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32373937748, 36946667300, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36848407335, 0, 45438341927, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438341752,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2267223636, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2303025447, 0, 2839896359,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839680632
]⟩

private def group63_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706523159, group63_pathWords46, 2, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords46.checked 17903706523159 = true from checked_of_cells (cells := group63_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, none, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w4994, none, some w5272,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, some w3987, none, some w5580, none, none, none, none, none, none,
  none, some w23, none, some w5582, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3645, some w1917, none, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23793, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25565
]
private def group63_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27189080625, 0, 36848431665,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 36273629509, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742817, 1699324705, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1645455685, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839896696
]⟩

private def group63_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706524183, group63_pathWords47, 2, [0, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords47.checked 17903706524183 = true from checked_of_cells (cells := group63_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w70, none, some w19883, none, none,
  some w26, some w2, none, some w636, some w422, some w69, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w2309, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, some w19945, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w17997, none, some w139, none, none, none, some w5272,
  none, some w7988, none, none, none, some w51, none, none, none, some w607, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3163, none, some w546, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3173,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23317, none, some w11059,
  none, none, none, some w3262, none, some w1993, none, none, none, some w17280, none, none,
  none, some w12578, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17506, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group63_pathWords48 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  701778986785, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 727013593720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612921905, 0, 18630613553, 0, 0, 0, 36848431665,
  0, 45438366257, 0, 0, 0, 18630613554, 0, 0, 0,
  36946990098, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36946997780, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 593987905, 0, 1233609505, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 1233609490, 0, 0,
  0, 2303025938, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2267100756, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group63_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706526223, group63_pathWords48, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords48.checked 17903706526223 = true from checked_of_cells (cells := group63_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w70, none, some w19883, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w19945, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17997, some w4327, some w139, some w1597, some w4994, some w1444, some w188,
  some w79, some w41, none, none, some w17, some w51, some w1616, none, some w1465, some w903, none, some w29330,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, some w5582, none, none, none, none, none, none, none, some w27949,
  some w35, some w29803, none, none, none, none, none, none, none, none, some w28342, some w29804,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group63_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 581519909665, 0,
  701778986785, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727013593720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612921905, 15724799777, 18630613553, 22708445985, 27189080625, 32367797025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22708445970, 0, 32367797010,
  36344994354, 0, 43861186674, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36848415015, 41390589287, 45438349607, 0,
  0, 0, 0, 0, 0, 0, 0, 39818826360, 45438349944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group63_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706526231, group63_pathWords49, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group63_pathWords49.checked 17903706526231 = true from checked_of_cells (cells := group63_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, some w70, none, none, none, none,
  some w26, some w2, some w136, some w636, none, some w69, none, some w50, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, some w833, some w1176,
  none, some w7513, none, none, none, none, none, none, some w34, some w2309, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w3094, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w6455, none, some w3535, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, some w2677, none, some w929, none, none, none, none, none, none,
  none, some w18578, none, some w5051, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8384, some w3376,
  none, some w894, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9111, none, some w1686, none, some w4979, none, none,
  none, none, none, none, none, some w11134, none, some w7836, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group63_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 0, 728116696165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 26864162930, 0,
  36344275730, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 36946736709, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 36273629510, 0, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1447666450, 1699324690,
  0, 2271559986, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730390341, 0, 2309169477, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 2309169478, 0, 2844205382, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group63_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706530319, group63_pathWords50, 2, [1, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords50.checked 17903706530319 = true from checked_of_cells (cells := group63_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w32461, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w4994, none, some w3536,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, some w2677, none, some w5580, none, none, none, none, none, none,
  none, some w18578, none, some w29135, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, some w1917, none, some w5493, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9111, none, some w631, none, some w17766, none, none,
  none, none, none, none, none, some w4974, none, some w25125, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group63_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 700389561445, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27189080625, 0, 36344275745,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 36946736709, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 0, 36273629510, 0, 43774347590, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 1699324705, 0,
  2303026977, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730390341, 0, 2309165637, 0, 2735896133, 0, 0,
  0, 0, 0, 0, 0, 2309165638, 0, 2737277254, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group63_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706530327, group63_pathWords51, 2, [0, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords51.checked 17903706530327 = true from checked_of_cells (cells := group63_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w13452, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w14, some w4994, some w320, some w5272,
  some w79, some w41, none, none, some w14889, some w51, some w15, some w15008, some w328, some w13016, some w1694, some w19248,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w87, some w21, some w3669, none, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w15394, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w11187, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12710
]
private def group63_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700641072280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 23211909921, 27189080625, 31764095777, 36848431665,
  40926265905, 45507564577, 0, 0, 15724799762, 18630613554, 23211909906, 27189080370, 31764095762,
  36848431410, 41390925122, 45438366002, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2736202838, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839687544
]⟩

private def group63_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706554903, group63_pathWords52, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group63_pathWords52.checked 17903706554903 = true from checked_of_cells (cells := group63_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w70, none, some w5915, none, none,
  some w26, some w2, none, some w600, none, some w69, none, some w50, none, none, none, some w476,
  none, none, none, some w5076, none, some w56, none, none, none, none, some w27, some w109,
  none, some w2459, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w31331, none, some w32602,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, some w1762, none, some w1743, none, some w1748,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w5825, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w1003, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w19240,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23597, none, some w3376,
  none, some w14626, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w3379, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w12709, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14812
]
private def group63_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581519909665, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591152960020, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580803367510, 0, 702102639190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 27189080850, 0,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36344838804, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438079864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1235449426, 0, 1699324690,
  0, 2268763154, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271552276, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2839622230, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839618424
]⟩

private def group63_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706587791, group63_pathWords53, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords53.checked 17903706587791 = true from checked_of_cells (cells := group63_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, none, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w26300, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w51, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, some w3651, some w280, some w4778, none, some w6477, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, none, some w2993, none, none, none, none,
  none, some w146, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w159, some w27672, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w7969, none, none, none, none, none, none, none, none, some w234, some w19240,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23637, some w472, none, none, none, some w642,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group63_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19767190817, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  0, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 0, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36300210774, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774200199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45438079864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1377007764, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group63_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706587799, group63_pathWords54, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group63_pathWords54.checked 17903706587799 = true from checked_of_cells (cells := group63_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w70, none, some w19885, none, none,
  some w26, some w2, some w698, none, some w793, some w69, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w1278, none, none,
  none, none, none, none, none, none, some w47, some w19944, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17986, none, none, none, none, some w320, some w1765,
  none, some w1772, none, none, none, none, none, none, some w328, some w1743, none, some w1748,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w18676,
  none, some w19244, none, none, none, none, none, none, none, none, none, some w19246,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9957, none, none,
  none, none, some w11110, some w7272, none, some w7295, none, none, none, none, none, none,
  some w9118, some w14626, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24382, none, some w25564, none, none, none, none, none, none,
  none, none, none, some w14812
]
private def group63_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 581519909665, 0,
  702102656545, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727013528440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289252145, 0, 0, 0, 0, 31764095777, 36848431905,
  0, 45438366497, 0, 0, 0, 0, 0, 0, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36848410935, 0, 45438345527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438346104,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643078705, 0, 0, 0, 0, 2022987297,
  2309191201, 0, 2839896625, 0, 0, 0, 0, 0, 0,
  1985255986, 2268763154, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2303025719, 0, 2839896631,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839618424
]⟩

private def group63_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706589711, group63_pathWords55, 2, [0, 1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords55.checked 17903706589711 = true from checked_of_cells (cells := group63_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w70, none, some w19885, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w19944, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17986, some w26002, some w1310, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w51, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, none, some w3279, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w18676,
  some w35, some w19244, none, none, none, none, none, none, none, none, some w28340, some w19246,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, none, none, some w14627, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group63_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519909665, 0,
  702102656545, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727013528440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289252145, 14907889185, 17825307185, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  32367796755, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36848410935, 41390589287, 45438345527, 0,
  0, 0, 0, 0, 0, 0, 0, 39818761080, 45438346104,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 0, 0,
  2268763169, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group63_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706589719, group63_pathWords56, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group63_pathWords56.checked 17903706589719 = true from checked_of_cells (cells := group63_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w12820, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w359, some w12819, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, none, none, none, none, some w14818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group63_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23162549025, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18916942610, 23162549010, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 0, 0,
  0, 0, 2839966497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group63_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706595863, group63_pathWords57, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group63_pathWords57.checked 17903706595863 = true from checked_of_cells (cells := group63_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, none, some w636, none, some w69, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w3094, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w14, some w1790, some w320, some w1765,
  some w1299, some w1772, none, none, none, some w51, some w15, some w1762, some w328, some w1743, some w1091, some w1748,
  none, none, none, none, some w3146, some w3656, none, some w3538, some w123, some w3688, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w4166, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3376,
  none, some w14626, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w12676, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group63_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 23211909921, 27189080865, 31764095777, 36848431905,
  41391973697, 45438366497, 0, 0, 0, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 41397146642, 45438366482, 0, 0, 0, 0, 23211884835, 27189080595,
  0, 36848431635, 40926265635, 45438366227, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2268763154, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2742162518, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group63_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706653199, group63_pathWords58, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group63_pathWords58.checked 17903706653199 = true from checked_of_cells (cells := group63_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w51, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w3987, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w14627, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group63_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2268763169, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group63_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706653207, group63_pathWords59, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group63_pathWords59.checked 17903706653207 = true from checked_of_cells (cells := group63_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, some w4432, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w31348, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32442, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, some w7378, none, some w7421, none, none, none, none,
  none, some w26824, none, some w27690, none, some w1168, none, none, none, none, none, none,
  none, some w27691, none, some w918, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8381, some w472, none, some w2661, none, some w1198,
  none, none, none, none, none, some w23873, none, some w24273, none, some w4758, none, none,
  none, none, none, none, none, some w2143, none, some w12741, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25036
]
private def group63_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 581056008790, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700387325080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946728564, 0, 43794200724, 0, 0, 0, 0,
  0, 27726065957, 0, 36316000549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 0, 36316000854, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1379571828, 1737073444, 0, 2309165652, 0, 2844222756, 0, 0, 0,
  0, 0, 1732879141, 0, 2269750053, 0, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2844213846, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887480
]⟩

private def group63_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706718871, group63_pathWords60, 2, [3, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group63_pathWords60.checked 17903706718871 = true from checked_of_cells (cells := group63_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w70, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w2745, some w2387, some w320, some w3536,
  some w79, some w41, none, none, some w17, some w359, some w2744, some w2386, some w328, some w3535, none, none,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w896, some w1168, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w5206, none, none, none, none, none, none, none, none, none, some w8384
]
private def group63_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23207715617, 26970006305, 31764095777, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23207715602, 26970006290, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41390589797, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1447666465, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1447666450
]⟩

private def group63_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706726935, group63_pathWords61, 3, [0, 1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group63_pathWords61.checked 17903706726935 = true from checked_of_cells (cells := group63_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w70, none, none, none, none,
  some w26, some w2, none, some w83, none, some w69, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w825, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w3094, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w2745, some w4994, some w320, some w5272,
  some w1299, some w7988, none, none, none, some w51, some w2744, some w692, some w328, some w903, some w124, some w88,
  none, none, none, none, some w3146, some w3656, none, some w3538, some w123, some w3688, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w1692, some w1948, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9111, none, some w1686, none, some w4979, none, none,
  none, none, none, none, none, some w1866, none, some w11178, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group63_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 23207715617, 27189080625, 31764095777, 36848431665,
  41391973697, 45438366257, 0, 0, 0, 18630613554, 23207715602, 27186993714, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23211884835, 27189080595,
  0, 36848431635, 40926265635, 45438366227, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 41391572837, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730390341, 0, 2309169477, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2735895638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group63_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706784271, group63_pathWords62, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group63_pathWords62.checked 17903706784271 = true from checked_of_cells (cells := group63_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group63_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w905, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w2745, some w4994, some w320, some w5272,
  some w79, some w41, none, none, some w17, some w51, some w2744, some w692, some w328, some w903, none, none,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w1692, some w896, some w5580, none, none, none, none, none, none,
  some w96, some w23, some w4611, some w5582, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9111, none, some w631, none, some w25124, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group63_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 23207715617, 27189080625, 31764095777, 36848431665,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23207715602, 27186993714, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390589797, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390601302, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730390341, 0, 2309165637, 0, 2737277253, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group63_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706784279, group63_pathWords63, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group63_pathWords63.checked 17903706784279 = true from checked_of_cells (cells := group63_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch15 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group63_seed0, group63_seed1, group63_seed2, group63_seed3, group63_seed4, group63_seed5, group63_seed6, group63_seed7, group63_seed8, group63_seed9, group63_seed10, group63_seed11, group63_seed12, group63_seed13, group63_seed14, group63_seed15, group63_seed16, group63_seed17, group63_seed18, group63_seed19, group63_seed20, group63_seed21, group63_seed22, group63_seed23, group63_seed24, group63_seed25, group63_seed26, group63_seed27, group63_seed28, group63_seed29, group63_seed30, group63_seed31, group63_seed32, group63_seed33, group63_seed34, group63_seed35, group63_seed36, group63_seed37, group63_seed38, group63_seed39, group63_seed40, group63_seed41, group63_seed42, group63_seed43, group63_seed44, group63_seed45, group63_seed46, group63_seed47, group63_seed48, group63_seed49, group63_seed50, group63_seed51, group63_seed52, group63_seed53, group63_seed54, group63_seed55, group63_seed56, group63_seed57, group63_seed58, group63_seed59, group63_seed60, group63_seed61, group63_seed62, group63_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
