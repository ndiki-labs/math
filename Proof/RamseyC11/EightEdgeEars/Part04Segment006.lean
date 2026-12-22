module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

import all RamseyC11.EightEdgeEars.Part04Segment005


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group11_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w14, some w2145, some w2334, some w4357,
  some w1482, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w134, some w319, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w2220, none, none, none, none,
  none, some w87, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w1376, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6414, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group11_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 23211909921, 27181811505, 31763634225, 36813760305,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630611475, 22588918179, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391524, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441001
]⟩

private def group11_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108559895, group11_pathWords0, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords0.checked 17902108559895 = true from checked_of_cells (cells := group11_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w2145, some w4345, some w188,
  some w1483, some w1404, none, none, some w17, some w51, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w2294, some w1921, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w4625, none, none, none, none, none, none, none, none, some w1376, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group11_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181811505, 32365631025, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36810487380, 40837019220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2742441001
]⟩

private def group11_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108561943, group11_pathWords1, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group11_pathWords1.checked 17902108561943 = true from checked_of_cells (cells := group11_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w1189, some w38, some w5920, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, some w260, some w700,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14940, some w202, some w15023, some w281, some w12979,
  some w8570, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w2340, some w267, some w1348,
  none, none, none, some w134, some w2074, some w1311, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, some w1996, some w162, some w365, none, none, none, none,
  none, some w10147, some w21, some w1066, some w1922, some w1675, none, none, none, none, none, none,
  some w9247, some w12978, some w1708, some w2551, none, none, none, none, none, none, none, some w115,
  some w170, some w8629, none, none, none, none, none, none, none, none, some w10299, some w19216,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w4754, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9149, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17800
]
private def group11_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 591150871585, 662372242465,
  728052954145, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165055265, 22675039009, 27721435425, 32373953569, 36311378209,
  40858186785, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946929474, 41398265154, 45507433234, 0, 0, 0, 18630611475, 23207250339, 27186991635,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27718621749, 32373936709, 36946724709, 41390606149, 45507420469, 0, 0, 0,
  0, 0, 0, 31181087574, 36308624214, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45501986119, 0,
  0, 0, 0, 0, 0, 0, 0, 41395057704, 45403825464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557760289, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557748054, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740352041
]⟩

private def group11_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108689175, group11_pathWords2, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords2.checked 17902108689175 = true from checked_of_cells (cells := group11_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w814, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w905, some w260, some w6597,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w3149, some w2334, none,
  some w79, some w283, none, none, some w17, some w51, some w203, some w692, none, none, some w267, none,
  none, none, none, some w134, some w2074, some w1311, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w1692, some w1922, some w9404, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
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
private def group11_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 728048497750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 27186991665, 31763634225, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 23207250339, 27186991635,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390606149, 45503031109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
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

private def group11_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108754455, group11_pathWords3, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords3.checked 17902108754455 = true from checked_of_cells (cells := group11_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w107, some w38, some w750, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, some w260, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w202, some w15006, some w2334, some w4357,
  some w1482, some w283, none, none, some w17, some w51, some w203, some w692, none, some w246, some w267, some w2221,
  none, none, none, some w134, some w2074, some w1311, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, some w1921, some w2083, none, none, none, none,
  none, some w87, some w21, some w1066, some w1922, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w1376, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group11_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 22675039009, 27186661665, 31763634225, 36813760305,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630611475, 23207250339, 27186991635,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 40837019220, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390606149, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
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

private def group11_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108819991, group11_pathWords4, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords4.checked 17902108819991 = true from checked_of_cells (cells := group11_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w19390, some w11666, some w132, some w15617, none, some w4440, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3330, none, none, none, none, some w8008, none,
  some w72, some w97, none, some w135, none, none, none, none, none, some w8016, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w8027, none, some w1513, none,
  none, none, none, none, none, none, none, none, some w2464, some w1679, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w291, some w14, some w245, some w3660, some w15152,
  some w6145, some w4830, none, none, some w6093, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w134, some w26402, some w15007, some w1742, some w15153, some w5025, some w3298, none, none,
  none, none, some w18188, some w11329, some w582, some w266, some w343, some w474, none, none, none, none,
  none, some w18254, some w9245, some w284, some w2080, some w4820, none, none, none, none, none, none,
  some w11343, none, some w5571, some w3547, none, none, none, none, none, none, none, none,
  some w18963, some w4823, none, none, none, none, none, none, none, none, some w3165, some w1794,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1702, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9979
]
private def group11_pathWords5 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 363048639025, 435007167025, 508224447265, 568386034225, 0,
  728069730865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371281078660, 0,
  517982987860, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  442939119685, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 489956148310, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 662249559175, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18630611505, 23211909921, 27188110113, 31764025905, 35523828273,
  40874963505, 45504358177, 0, 0, 15728924274, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18630611475, 22690539939, 27187947939,
  31764025875, 35524127139, 40874963475, 45504356883, 0, 0, 0, 0, 23120292228,
  27683694980, 32373941844, 36946650708, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 26327291973, 30622259269, 36946650981, 41390602309, 43774277701, 0, 0, 0,
  0, 0, 0, 30663083094, 0, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 0, 41391903879, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1418306337, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445177732
]⟩

private def group11_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112688647, group11_pathWords5, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group11_pathWords5.checked 17902112688647 = true from checked_of_cells (cells := group11_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w291, some w14, some w245, some w3660, some w15152,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w4609, some w474, none, none, none, none,
  none, some w87, some w21, none, some w5850, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w6847, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group11_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18630611505, 23211909921, 27188110113, 31764025905, 35523828273,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390598020, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 1985251617,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group11_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112623127, group11_pathWords6, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group11_pathWords6.checked 17902112623127 = true from checked_of_cells (cells := group11_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1823, some w740, some w383, none, some w387, none, some w11721, none, some w4867, none, none,
  none, some w382, none, some w386, none, some w31646, none, none, none, none, none, some w30241,
  none, some w30503, none, none, none, some w741, none, none, none, none, some w19440, some w13325,
  some w72, some w311, some w757, some w2706, none, none, none, none, none, some w3705, none, some w252,
  none, none, none, none, none, none, none, none, some w1004, some w3001, none, some w32960,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w722, none, none, none, none, none,
  none, none, none, none, none, some w1545, none, none, none, none, none, none,
  none, none, none, none, none, some w25766, none, some w6097, some w202, some w7326, some w2254, none,
  some w6147, some w4831, none, none, some w26100, some w3969, some w203, some w4996, some w2253, none, some w28713, some w29988,
  none, none, none, none, some w14968, none, some w27040, none, some w2895, some w29986, none, none,
  none, none, some w26549, some w14990, some w582, some w266, some w3409, some w6187, none, none, none, none,
  none, some w6105, some w3984, some w4164, some w3679, some w30023, none, none, none, none, none, none,
  some w15069, some w28075, some w28509, some w29987, none, none, none, none, none, none, none, some w2502,
  some w2024, some w29992, none, none, none, none, none, none, none, none, some w28727, some w15379,
  none, none, none, none, none, none, none, none, none, some w29213, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w25716, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23795, none, none, none, some w10064,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9190
]
private def group11_pathWords7 : PathTable 10 := ⟨#[
  0, 165160720945, 251665864225, 306646197025, 0, 443548279585, 0, 591147717745, 0,
  728118944305, 0, 0, 0, 306646197010, 0, 443548279570, 0, 591146730850,
  0, 0, 0, 0, 0, 305251322275, 0, 421297228195, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 380544034420, 442687461460,
  517982987860, 591147398740, 662249568340, 728115652180, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 499702706470, 591147398230, 0, 728085500710, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249567320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388427145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572996209, 0, 19165387313, 22675039009, 27721767473, 31231419169, 0,
  40924176945, 45507434017, 0, 0, 15728985874, 19165387314, 22675038994, 27721767474, 31231419154,
  0, 41390916962, 45505343794, 0, 0, 0, 0, 23120546211, 0,
  30373415331, 0, 40924176915, 45505343779, 0, 0, 0, 0, 23784006004,
  26327291988, 32373941844, 36946650708, 40920884820, 45507225172, 0, 0, 0, 0,
  0, 26368116549, 32373936741, 36946712389, 41390597957, 45507228261, 0, 0, 0,
  0, 0, 0, 31231419174, 36946670678, 40890733350, 45505343782, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 45505454871, 0,
  0, 0, 0, 0, 0, 0, 0, 41391584344, 43774276696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790058889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2844090929, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1647409236, 0, 0, 0, 2736879188, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201766
]⟩

private def group11_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592824327, group11_pathWords7, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 51
  validPaths := (show group11_pathWords7.checked 17901592824327 = true from checked_of_cells (cells := group11_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w275, some w1421,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, some w289, none, none, some w142,
  none, none, none, some w134, none, some w2596, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, some w1996, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w159, some w23, some w2216, some w10341, none, none, none, none, none, none, none, some w200,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w234, some w1485,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, some w7788, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group11_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 31768290081, 36344932641,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27788585379,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41394907254, 45400414326, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 2023372065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group11_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902133592983, group11_pathWords8, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group11_pathWords8.checked 17902133592983 = true from checked_of_cells (cells := group11_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w275, some w1421,
  some w1905, some w141, none, none, some w17, some w273, some w15, some w2168, some w289, none, none, some w142,
  none, none, none, some w134, none, some w2596, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, some w1996, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w355, some w1485,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, some w9116, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8405, some w1140, none, none, none, none, none, none,
  none, none, none, some w5216
]
private def group11_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 36344932641,
  41395058721, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27788585379,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 36344932644, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 1971954465,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839126, 2309170262, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263
]⟩

private def group11_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902134117143, group11_pathWords9, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group11_pathWords9.checked 17902134117143 = true from checked_of_cells (cells := group11_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w275, some w1421,
  some w1727, some w141, none, none, some w17, some w51, some w15, some w373, some w289, none, some w267, some w142,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, some w1996, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3382
]
private def group11_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 31768290081, 36344932641,
  41398265121, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31768290066,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844078372
]⟩

private def group11_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902137787287, group11_pathWords10, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group11_pathWords10.checked 17902137787287 = true from checked_of_cells (cells := group11_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w1543, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w10153, some w275, some w1421,
  some w13135, some w141, none, none, some w17, some w51, some w15, some w373, some w289, none, some w267, some w142,
  none, none, none, some w134, some w319, some w2596, some w3659, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w1996, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w1577, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w1710, some w192, none, none, none, none, none, none, none, some w1468,
  some w13142, some w7993, none, none, none, none, none, none, none, none, some w1711, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25173
]
private def group11_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 507415927345, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27788552481, 31768290081, 36344932641,
  41395189281, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31768290066,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 22588918179, 27788585379,
  31713495459, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41391773814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41398125159, 45505253991, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740483625
]⟩

private def group11_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902137789207, group11_pathWords11, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords11.checked 17902137789207 = true from checked_of_cells (cells := group11_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w2002, some w1543, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w14, some w15016, some w275, some w15155,
  some w1482, some w2153, none, none, some w17, some w51, some w15, some w5533, some w289, some w246, some w267, some w2173,
  none, none, none, some w134, some w319, some w2596, some w3659, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w10202, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w15067, some w23, some w15343, some w192, none, none, none, none, none, none, none, some w115,
  some w13142, some w2606, none, none, none, none, none, none, none, none, some w18979, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w5497, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14716, some w2874, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group11_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 443364693025, 507415927345, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 23211909921, 27253778721, 31768290081, 35810158881,
  40860275745, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27710293314, 31768290066,
  36947060034, 41398265154, 45505475346, 0, 0, 0, 18630611475, 22588918179, 27788585379,
  31713495459, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 35810158884, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 31047832614, 36946650198, 41397277734, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41398125159, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41397134424, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2555802401, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2587382822, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441001
]⟩

private def group11_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902137920023, group11_pathWords12, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords12.checked 17902137920023 = true from checked_of_cells (cells := group11_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, some w1189, some w38, some w5920, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, some w559, some w700,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14940, some w202, some w15023, some w2254, some w12979,
  some w8570, some w1335, none, none, some w17, some w3969, some w203, some w4996, some w2253, some w2340, some w267, some w1348,
  none, none, none, some w9208, none, some w10148, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w1996, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w1675, none, none, none, none, none, none,
  some w96, some w12978, some w1708, some w2551, none, none, none, none, none, none, none, some w115,
  some w170, some w10361, none, none, none, none, none, none, none, none, some w5034, some w19216,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7258, none, none, some w4754, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9149, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17800
]
private def group11_pathWords13 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 591150871585, 662372242465,
  728052954145, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165055265, 22675039009, 27721435425, 31231419169, 36311378209,
  40858186785, 45507433249, 0, 0, 15729124674, 19165387314, 22675038994, 27721767474, 31231419154,
  36946929474, 41398265154, 45507433234, 0, 0, 0, 19165385235, 0, 27721765395,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36308624214, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45505253959, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 45403825464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732608801, 0,
  0, 2557760289, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557748054, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740352041
]⟩

private def group11_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902138049303, group11_pathWords13, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group11_pathWords13.checked 17902138049303 = true from checked_of_cells (cells := group11_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, some w107, some w38, some w750, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, some w559, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w202, some w15006, some w2254, some w27585,
  some w1482, some w11622, none, none, some w17, some w3969, some w203, some w4996, some w2253, some w246, some w267, some w11621,
  none, none, none, some w9208, none, some w10148, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w10202, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w2606, none, none, none, none, none, none, none, none, some w5034, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7258, none, none, some w14688, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group11_pathWords14 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 22675039009, 27186661665, 31231419169, 35776604449,
  40860275745, 45505344289, 0, 0, 15729124674, 19165387314, 22675038994, 27721767474, 31231419154,
  36947060034, 41398265154, 45505344274, 0, 0, 0, 19165385235, 0, 27721765395,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 35810158884, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732608801, 0,
  0, 2555671329, 2742440993, 0, 0, 0, 0, 0, 0,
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

private def group11_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902138180119, group11_pathWords14, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group11_pathWords14.checked 17902138180119 = true from checked_of_cells (cells := group11_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, some w143, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w14, some w15016, some w275, some w15155,
  some w1482, some w2153, none, none, some w17, some w51, some w15, some w5533, some w289, some w246, some w267, some w2173,
  none, none, none, some w134, none, some w2596, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w10202, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w2606, none, none, none, none, none, none, none, none, some w1376, some w5297,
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
private def group11_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 508218087985, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 23211909921, 27253778721, 31768290081, 35810158881,
  40860275745, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27710293314, 31768290066,
  36947060034, 41398265154, 45505475346, 0, 0, 0, 18630611475, 0, 27788585379,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 35810158884, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45403694904,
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

private def group11_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902142112279, group11_pathWords15, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords15.checked 17902142112279 = true from checked_of_cells (cells := group11_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells16 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, some w2281, some w4967, some w515, none, none, none,
  none, none, none, none, none, some w8397, some w2282, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group11_pathWords16 : PathTable 10 := ⟨#[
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
  1451860772, 1754935588, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935589, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group11_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162956951, group11_pathWords16, 3, [3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords16.checked 17902162956951 = true from checked_of_cells (cells := group11_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, none, some w31040, some w31402, none, some w5635, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4664, none, none, none, none, some w10380, some w109,
  some w1698, none, some w62, some w135, none, none, none, none, none, none, none, none,
  some w1101, some w1680, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, some w8726, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w11243, some w26101, some w342, some w2535, some w26640, some w27179, some w27611,
  some w13112, some w8645, none, none, some w11257, some w349, some w2592, none, none, none, none, none,
  none, none, none, some w134, some w2330, none, some w27325, some w27751, some w7944, some w30003, none, none,
  none, none, some w11287, some w26972, some w352, some w4599, some w584, some w326, none, none, none, none,
  none, some w146, some w1945, none, some w2547, some w2126, none, none, none, none, none, none,
  some w12946, some w2759, none, none, none, none, none, none, none, none, none, some w13036,
  some w2896, some w11562, none, none, none, none, none, none, none, none, some w11511, some w3292,
  none, none, none, none, none, none, none, none, none, some w11563, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6387,
  some w1640, none, none, none, none, some w25726, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23641, none, none, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, some w7817
]
private def group11_pathWords17 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 0, 517079210545, 581503719985, 0,
  728120971825, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 352517195620, 444690797140,
  509115306580, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  0, 0, 0, 662249698885, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 662249490055, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006075953, 15729050913, 18631729953, 22658261793, 26930092593, 31747906097, 36042873393,
  40926204465, 45507560737, 0, 0, 15729124434, 18631729938, 22658261778, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  32317450659, 36343982499, 40926204435, 45506384403, 0, 0, 0, 0, 22073149284,
  28078969428, 32373936724, 36946650468, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373941574, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946728039, 41390593127, 43774199431, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593128, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1183425313, 1451860769, 0, 0,
  0, 0, 2844149025, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1379571812, 0, 0, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737337925
]⟩

private def group11_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902167155335, group11_pathWords17, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group11_pathWords17.checked 17902167155335 = true from checked_of_cells (cells := group11_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w19512, some w2612, some w148, none, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w302, some w3977, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w4143, some w303, some w5002, none, none, none,
  none, none, none, some w18101, none, some w18371, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w146, some w1945, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w19072, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group11_pathWords18 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 448643897905, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 27238441761, 31516631841, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23463568146, 27238441746, 31516631826,
  0, 0, 0, 0, 0, 0, 18646340115, 0, 28040243619,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774477911, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group11_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902163477143, group11_pathWords18, 3, [0, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords18.checked 17902163477143 = true from checked_of_cells (cells := group11_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w245, some w3660, some w4586,
  some w2604, some w283, none, none, some w17, some w349, some w15, some w258, some w708, none, some w267, none,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w1849, some w2900, none, none, none, none,
  none, some w671, some w21, none, some w1484, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, none, none, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group11_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27188110113, 31764025905, 36058602033,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391785829, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  0, 0, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group11_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902188118551, group11_pathWords19, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group11_pathWords19.checked 17902188118551 = true from checked_of_cells (cells := group11_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w275, some w1421,
  some w79, some w141, none, none, some w17, some w349, some w15, some w373, some w289, none, none, some w142,
  none, none, none, some w134, none, some w2596, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, some w1996, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w10341, none, none, none, none, none, none, none, some w115,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w348, some w1485,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8405
]
private def group11_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 31768290081, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27788585379,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 36344932644, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45400414326, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839126
]⟩

private def group11_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902196507415, group11_pathWords20, 3, [0, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group11_pathWords20.checked 17902196507415 = true from checked_of_cells (cells := group11_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, some w2612, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w907, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w18370, some w275, some w4586,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, some w289, none, some w267, none,
  none, none, none, some w134, none, some w2596, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, some w1849, some w2900, none, none, none, none,
  none, some w671, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group11_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 517094939185, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28005538353, 31768290081, 36058602033,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 27788585379,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 0, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group11_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902204895767, group11_pathWords21, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords21.checked 17902204895767 = true from checked_of_cells (cells := group11_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w13366, none, some w6582, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, none, none, some w1673, some w188,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12936, some w5264, none, some w165, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w200,
  none, some w1347, none, none, none, none, none, none, none, none, none, some w5046,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17251,
  none, none, some w6400, some w11137, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w12575, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w14804, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group11_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581492609620, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 0, 0, 32373957921, 36946990113,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32364520740, 36343288100, 0, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 0, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1160149137, 0, 0, 2023372321,
  2309186849, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2299749668, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2836604263,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group11_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827414679, group11_pathWords22, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group11_pathWords22.checked 17901827414679 = true from checked_of_cells (cells := group11_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, some w15624, none, some w13449, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w4865,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w15737, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, none, none, some w2539, some w188,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4583, some w5264, none, some w165, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w15204,
  none, some w15438, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, none, some w6400, some w9137, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w17536, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w351, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group11_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 580384339540, 0, 700507956820, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726174876280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 0, 0, 31763610257, 36946990113,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32364504660, 36343288100, 0, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795995175, 0, 45385929767, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 0, 2023372321,
  2309187361, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2299750180, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group11_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827480087, group11_pathWords23, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group11_pathWords23.checked 17901827480087 = true from checked_of_cells (cells := group11_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w1103, none, none, none, some w4015,
  none, some w859, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, some w31307, none, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, some w5630, none, none, none, none, none, none, some w5, some w11704, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1310, some w14, none, some w2539, none,
  some w79, some w41, none, none, some w12774, some w683, some w15, none, none, none, some w1694, none,
  none, none, none, some w678, some w5243, none, some w2333, some w13008, some w16, some w13214, none, none,
  none, none, some w1320, some w22, some w4583, some w4795, some w3409, some w6516, none, none, none, none,
  none, some w1479, some w21, some w12977, some w6155, some w1241, none, none, none, none, none, none,
  some w1502, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w11575, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12522, none, some w631, none, some w7835, none, none,
  none, none, none, none, none, some w24251, none, some w9190, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group11_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 700507972930, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 580250707540, 0, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 580250707030, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17825307185, 23211909921, 0, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 15721784642, 18630611250, 23211909906, 0, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611235, 22588918035, 0,
  31763601827, 36800189475, 40926265875, 45390124067, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946671140, 40920884820, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36265669189, 41390924357, 45507228229, 0, 0, 0,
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
  0, 0, 1737036357, 0, 2309165637, 0, 2844201541, 0, 0,
  0, 0, 0, 0, 0, 2266604326, 0, 2844201766, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group11_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827443223, group11_pathWords24, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 38
  validPaths := (show group11_pathWords24.checked 17901827443223 = true from checked_of_cells (cells := group11_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w1328, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w13449, none, none, none, none, none, some w4, none, some w252,
  none, some w5630, none, none, none, none, none, none, some w5, some w905, none, some w4865,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w15736, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14876, some w1310, some w202, some w6106, some w2539, none,
  some w79, some w41, none, none, some w1268, some w683, some w203, some w4774, none, none, none, none,
  none, none, none, some w14912, some w14969, some w6110, some w2333, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, some w343, some w6516, none, none, none, none,
  none, some w1479, some w21, some w1692, some w3679, some w7973, none, none, none, none, none, none,
  some w1502, some w23, some w4611, some w19085, none, none, none, none, none, none, none, some w15203,
  some w2024, some w15437, none, none, none, none, none, none, none, none, some w15254, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4962, some w149, none, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12522, none, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, some w25086
]
private def group11_pathWords25 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 700507956820, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726170752120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13527971985, 17825307185, 22675039009, 26381687345, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 22675038994, 27186991410, 0,
  0, 0, 0, 0, 0, 0, 18625300755, 23123691795, 27181680915,
  31763601827, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 41390601812, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650949, 41390597957, 43781747269, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390601302, 43781747750, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2736359206
]⟩

private def group11_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827738135, group11_pathWords25, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group11_pathWords25.checked 17901827738135 = true from checked_of_cells (cells := group11_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1125, none, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, some w1103, none, none, none, none,
  none, some w859, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w461, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w11704, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w202, some w2075, some w2539, none,
  some w79, some w41, none, none, some w12774, some w683, some w203, some w4774, none, none, some w1694, none,
  none, none, none, some w678, some w11297, some w4335, some w2333, some w13008, some w16, some w13214, none, none,
  none, none, some w1320, some w22, none, some w1820, some w928, some w1746, none, none, none, none,
  none, some w1479, some w21, some w12977, some w896, some w1241, none, none, none, none, none, none,
  some w1502, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w11575, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17355, none, some w1223,
  none, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w3265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9173
]
private def group11_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 700507972930, 0, 0, 0, 0, 0, 434900535715, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580250707030, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 22675039009, 27186993713, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 15721784642, 18630611250, 22675038994, 27186991410, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611235, 23207221667, 27186991395,
  31763601827, 36800189475, 40926265875, 45390124067, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36946671188, 41391584852, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36265669189, 41390589797, 45507228229, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699186963, 0, 2271560211, 0, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604024
]⟩

private def group11_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827703319, group11_pathWords26, 3, [2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group11_pathWords26.checked 17901827703319 = true from checked_of_cells (cells := group11_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, some w529, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w477, none, some w1044, some w354, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w3079,
  none, some w2183, some w2842, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11769,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w1572, some w1421,
  some w1727, some w141, none, none, some w26010, some w683, some w15, some w10155, some w851, some w5266, some w124, some w142,
  none, none, none, some w134, none, some w3976, some w3531, some w8534, some w123, some w176, none, none,
  none, none, some w787, some w82, some w8524, some w18620, some w684, some w3294, none, none, none, none,
  none, some w146, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w159, some w90, some w11465, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w13192, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3514, some w1615, some w4978, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17601, some w14806, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group11_pathWords27 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519383090,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690813460,
  0, 581518922260, 662372241940, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726474504310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 32373941569, 36344932641,
  41398265121, 45507564321, 0, 0, 15156461970, 18630611250, 23211909906, 27792590130, 32373953554,
  36344932626, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540355, 36344961315, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 32373953044, 36344899860, 40926261780, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 39279736950, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951321, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309182482, 2557891346, 2843956242, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435995256,
  2837791032, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group11_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902372668303, group11_pathWords27, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group11_pathWords27.checked 17902372668303 = true from checked_of_cells (cells := group11_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w15738, none, none, none, none, none, some w4, none, none,
  none, some w11765, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, none, some w6119, some w7363,
  some w1727, some w283, none, none, some w1268, some w683, some w15, none, none, none, some w4361, some w15440,
  none, none, none, some w18086, some w5243, none, some w7341, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w352, some w266, some w15255, some w11595, none, none, none, none,
  none, some w146, some w21, none, some w11461, some w29704, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w13192, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w9976, none, none, none, none, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, none, some w2662,
  none, none, none, none, none, none, none, none, none, some w1194
]
private def group11_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 726177113380, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726177112645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 0, 31763609745, 36344838801,
  41398265121, 43896951841, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 38982346050, 45386069586, 0, 0, 0, 18562386195, 22588918035, 0,
  31763601795, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 32373936724, 36946650708, 38982346020, 45386069540, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 38982345285, 45386069541, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951321, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1411807281, 0, 0,
  0, 0, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 0, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843939397
]⟩

private def group11_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901835799191, group11_pathWords28, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group11_pathWords28.checked 17901835799191 = true from checked_of_cells (cells := group11_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, some w13366, none, some w15738, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, some w188,
  some w1727, some w1404, none, none, some w1268, some w683, some w15, none, some w6468, none, some w4361, some w15440,
  none, none, none, some w6888, some w7311, none, some w6919, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w12936, some w5264, some w15255, some w165, none, none, none, none,
  none, some w146, some w21, some w18613, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w11594,
  none, none, none, none, none, none, none, none, none, some w13192, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, some w12575, none, some w1051,
  none, none, none, none, none, none, none, some w2429, none, some w4326, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25458
]
private def group11_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581492609620, 0, 726177113380, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 36946990113,
  41398265121, 45503370273, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 38982346050, 45386069586, 0, 0, 0, 17807411475, 22583805795, 0,
  32364447075, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 32364520740, 36343288100, 38982346020, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288101, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45384750648,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951321, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 2299749668, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2844222245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836551224
]⟩

private def group11_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901835801239, group11_pathWords29, 3, [3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords29.checked 17901835801239 = true from checked_of_cells (cells := group11_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w3203, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1310, some w14, none, some w6119, some w188,
  some w79, some w1404, none, none, some w1268, some w683, some w15, none, some w6468, none, some w4361, none,
  none, none, none, some w678, some w5243, none, some w6919, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w5264, some w5277, some w165, none, none, none, none,
  none, some w1479, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, none, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w11594,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group11_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 726155163220, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17825307185, 23211909921, 0, 31763609745, 36946990113,
  40926265905, 45503370273, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 22588918035, 0,
  32364447075, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36343288100, 38960395860, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45384750648,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group11_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901835803159, group11_pathWords30, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group11_pathWords30.checked 17901835803159 = true from checked_of_cells (cells := group11_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w32769, none, none, none, none, none, some w4, none, none,
  none, some w11765, none, none, none, none, none, none, some w5, none, none, some w10472,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1310, some w14, none, some w6119, none,
  some w79, some w283, none, none, some w1268, some w683, some w15, none, none, none, some w4361, none,
  none, none, none, some w14912, some w5243, some w6110, some w7341, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, some w28256, some w11595, none, none, none, none,
  none, some w1479, some w21, some w284, some w11461, some w15439, none, none, none, none, none, none,
  some w1502, some w23, some w13067, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w24347, none, some w17872,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w2285, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group11_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 726177097300, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726177112645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726177096790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17825307185, 23211909921, 0, 31763609745, 0,
  40926265905, 43896951841, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 38982346050, 0, 0, 0, 0, 18625300755, 22588918035, 27181680915,
  31763601795, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 38982329940, 45386069540, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650981, 38982345285, 45386068549, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38982329430, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2299733588, 0, 2836629284, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group11_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901835864599, group11_pathWords31, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords31.checked 17901835864599 = true from checked_of_cells (cells := group11_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w15624, none, some w790, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w10472,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w15737, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18040, some w139, some w14, none, some w6119, some w188,
  some w79, some w1404, none, none, some w1268, some w683, some w15, none, some w6468, none, some w4361, none,
  none, none, none, some w678, some w7311, some w6110, some w6919, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4788, some w5264, some w1403, some w165, none, none, none, none,
  none, some w1479, some w21, some w18658, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, some w13067, some w192, none, none, none, none, none, none, none, some w15204,
  some w170, some w15438, none, none, none, none, none, none, none, none, some w18792, some w11594,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9137, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17598, some w25459, none, none, none, none, none, none, none, none,
  none, some w14772
]
private def group11_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 580384339540, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726177096790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726174876280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14583756945, 18630613553, 23211909921, 0, 31763609745, 36946990113,
  40926265905, 45503370273, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 22583805795, 27181680915,
  32364447075, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364443220, 36343288100, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36796002885, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38982329430, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795995175, 40853718375, 45385929767, 0,
  0, 0, 0, 0, 0, 0, 0, 38980108920, 45384750648,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309187361, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435077688,
  2836559416, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322265
]⟩

private def group11_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901835866647, group11_pathWords32, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group11_pathWords32.checked 17901835866647 = true from checked_of_cells (cells := group11_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w3203, none, none, none, none, none, some w4, none, some w252,
  none, some w11765, none, none, none, none, none, none, some w5, none, none, some w19915,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, some w15736, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14876, some w1310, some w202, some w6106, some w6119, none,
  some w79, some w283, none, none, some w1268, some w683, some w203, some w4774, none, none, some w4361, none,
  none, none, none, some w678, some w14969, some w4335, some w7341, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, some w5277, some w11595, none, none, none, none,
  none, some w1479, some w21, some w18654, some w11461, some w19205, none, none, none, none, none, none,
  some w1502, some w23, some w18787, some w29702, none, none, none, none, none, none, none, some w15203,
  some w4600, some w15437, none, none, none, none, none, none, none, none, some w15254, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12488, some w1703, none, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group11_pathWords33 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 726155163220, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 726177112645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726155162710, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726170752120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13527971985, 17825307185, 22675039009, 26381687345, 31763609745, 0,
  40926265905, 43896951841, 0, 0, 13313205570, 18630611250, 22675038994, 27186991410, 0,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 23123691795, 27186991395,
  31763601795, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 38960395860, 45386069540, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36795737925, 38982345285, 45385672517, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38960395350, 45386069030, 0, 0,
  0, 0, 0, 0, 0, 36795737415, 40853726535, 45385672007, 0,
  0, 0, 0, 0, 0, 0, 0, 38975984760, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1445230641, 1699185441, 0,
  0, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group11_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901836061207, group11_pathWords33, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group11_pathWords33.checked 17901836061207 = true from checked_of_cells (cells := group11_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w905, none, some w10472,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w202, some w2075, some w6119, none,
  some w79, some w283, none, none, some w1268, some w683, some w203, some w4774, none, none, some w4361, none,
  none, none, none, some w678, some w18201, some w6110, some w7341, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, some w7914, some w1766, some w8616, none, none, none, none,
  none, some w1479, some w21, some w1692, some w2392, some w15439, none, none, none, none, none, none,
  some w1502, some w23, some w13067, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, some w11125, none, some w3265, none, none, none, none,
  none, none, none, some w4753, none, some w14837, none, none, none, none, none, none,
  none, none, none, some w9173
]
private def group11_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 726177096790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 22675039009, 27186993713, 31763609745, 0,
  40926265905, 43896951841, 0, 0, 13313205570, 18630611250, 22675038994, 27186991410, 0,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 23207221635, 27181680915,
  31763601795, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36795741780, 40853730900, 45385676372, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650949, 40853718885, 45386068549, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38982329430, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 2299733078, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 2309165639, 0, 2843939399,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604024
]⟩

private def group11_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901836124695, group11_pathWords34, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords34.checked 17901836124695 = true from checked_of_cells (cells := group11_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, some w1328, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, some w1103, none, none, none, none,
  some w5881, some w19467, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w461, none, none, none, none, none, some w4, none, none,
  some w196, some w19863, none, none, none, none, none, none, some w5, none, some w1513, some w4865,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w1494, some w19916, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18032, some w139, some w14, some w245, some w1344, none,
  some w79, some w41, none, none, some w1268, some w683, some w15, some w258, some w7343, none, none, none,
  none, none, none, some w678, some w18198, some w6110, some w5540, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, some w7914, some w343, some w8616, none, none, none, none,
  none, some w1479, some w21, some w284, some w2080, some w7973, none, none, none, none, none, none,
  some w1502, some w23, some w18791, some w3547, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w18790, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12522, none, none, none, some w11179, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group11_pathWords35 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 700507972930, 0, 0, 0, 0, 371384785315, 435007134115, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700507760485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726170821960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13545851025, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 27188110098, 31764025650,
  0, 0, 0, 0, 0, 0, 18630611235, 23205284115, 27181680915,
  31764025635, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36795741780, 41390601812, 45385676372, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650981, 41390602309, 43781747269, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38976062550, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38976054600, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737036357, 0, 0, 0, 2735896645, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group11_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901844251159, group11_pathWords35, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group11_pathWords35.checked 17901844251159 = true from checked_of_cells (cells := group11_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w15535, none, some w132, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, some w3010, none, none, none, some w3699,
  some w5881, none, some w15580, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w3735, none, none, none, none, none, some w4, none, none,
  some w196, some w7505, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, some w245, some w1344, none,
  some w79, some w283, none, none, some w1268, some w683, some w15, some w258, some w7343, none, some w4361, none,
  none, none, none, some w678, some w7858, some w8493, some w7882, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, some w6487, some w326, none, none, none, none,
  none, some w1479, some w21, none, some w282, some w6964, none, none, none, none, none, none,
  some w1502, some w23, some w1623, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w1702, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, some w17599, none,
  none, none, none, none, none, none, none, none, some w7808
]
private def group11_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384793745, 0, 508224447265, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 726177113410, 0, 0, 0, 298089322915, 371384785315, 0, 508223953315,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726170634085, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 43896951841, 0, 0, 13313205570, 18630611250, 23211909906, 27188110098, 31764025650,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 23211415971, 27787401635,
  31763630355, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 38976124500, 43774408276, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 41390606181, 45385680741, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390605398, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1418306337, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 2435348052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586912837
]⟩

private def group11_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901856768535, group11_pathWords36, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group11_pathWords36.checked 17901856768535 = true from checked_of_cells (cells := group11_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w418, some w141, none, none, some w17, some w121, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1620, some w1388, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w1447, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group11_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  41397146657, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36947060004, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group11_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632848279, group11_pathWords37, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group11_pathWords37.checked 17902632848279 = true from checked_of_cells (cells := group11_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w107, none, some w117, none, none,
  none, some w2, none, none, some w1117, none, none, some w8093, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w3741, none, none, none, none, none, some w4, none, some w7474,
  none, some w10468, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w15112, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, some w12937, some w1693, some w10271, some w456,
  none, none, none, some w2741, some w14954, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w6124, some w9325, some w6491, some w11587, none, none, none, none,
  none, some w191, some w21, some w27936, some w9360, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, some w751, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w12677, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7294
]
private def group11_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728117634370, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 728117679700, 0, 0, 0, 0, 0,
  444690797125, 0, 591152943685, 0, 702637544005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366544225, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32366486850,
  36946666818, 40922867010, 43914847554, 0, 0, 0, 17740302755, 22583605395, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366532180, 36947058980, 40922912340, 43914846500, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36833727045, 41397129797, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  2271560241, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2742424133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838632056
]⟩

private def group11_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632846871, group11_pathWords38, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group11_pathWords38.checked 17902632846871 = true from checked_of_cells (cells := group11_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w59, some w107, none, some w542, none, none,
  some w26, some w2, some w285, some w477, some w422, some w473, none, some w2472, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w607, some w3410, some w142,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, some w684, some w546, none, none, none, none,
  none, some w773, some w86, none, some w564, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9990, none, none, none, some w4761, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group11_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 517983327265, 591152960545, 0,
  728120906785, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517983327250, 591152960530,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044293, 0, 0, 0, 2844209477, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group11_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632850207, group11_pathWords39, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group11_pathWords39.checked 17902632850207 = true from checked_of_cells (cells := group11_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, some w254, some w246, some w85, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group11_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  36947060034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group11_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632850231, group11_pathWords40, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group11_pathWords40.checked 17902632850231 = true from checked_of_cells (cells := group11_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w107, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, some w246, none, some w142,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w1388, some w162, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group11_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591152960545, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  36947060034, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36947060004, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group11_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632850327, group11_pathWords41, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group11_pathWords41.checked 17902632850327 = true from checked_of_cells (cells := group11_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1483, some w1469, none, none, some w17, some w121, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w1388, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1447, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w3137
]
private def group11_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40923190305, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36947060004, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209445
]⟩

private def group11_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632852119, group11_pathWords42, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group11_pathWords42.checked 17902632852119 = true from checked_of_cells (cells := group11_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, some w107, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, some w246, none, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w266, some w162, some w165, none, none, none, none,
  none, some w191, some w21, some w1447, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w3520, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group11_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 591152960545, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  36947060034, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36946650708, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2844222005, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group11_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632852247, group11_pathWords43, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group11_pathWords43.checked 17902632852247 = true from checked_of_cells (cells := group11_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w107, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w448, some w1313, some w188,
  some w80, some w1275, none, none, some w17, some w121, some w1412, none, some w254, some w246, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w871, some w160, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w1106, none, none, none, none, some w244, none, none, none, none, some w1840, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group11_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27793175585, 32366810145, 36946990113,
  40926266145, 45507560225, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  36947060034, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group11_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632858167, group11_pathWords44, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group11_pathWords44.checked 17902632858167 = true from checked_of_cells (cells := group11_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w418, some w141, none, none, some w17, some w121, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w522, none, some w277, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8379,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group11_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  41397146657, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161398049, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group11_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632911767, group11_pathWords45, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group11_pathWords45.checked 17902632911767 = true from checked_of_cells (cells := group11_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w1239, some w2218, none, none, none, none,
  none, some w146, some w21, some w1447, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12466,
  none, none, none, some w17548, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14647, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group11_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 40922850900, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1160218929, 0, 0, 0,
  2302108961, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2302108964, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group11_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632913559, group11_pathWords46, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords46.checked 17902632913559 = true from checked_of_cells (cells := group11_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w418, some w141, none, none, some w17, some w121, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w1447, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8379,
  none, none, none, some w2067, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8450
]
private def group11_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  41397146657, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161398049, 0, 0, 0,
  2309182497, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838839928
]⟩

private def group11_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632913687, group11_pathWords47, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group11_pathWords47.checked 17902632913687 = true from checked_of_cells (cells := group11_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w107, none, some w117, none, none,
  some w26, some w2, some w1361, some w83, none, some w473, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w694,
  none, some w5634, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w7856, none, none, some w1324,
  none, some w1469, none, none, none, none, some w7855, none, none, some w3991, none, some w3859,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2339, none, some w739, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w10345,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w3951, none, none, some w17547, none, some w545, none, none, none, none, some w6840, none,
  none, some w24376, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w4761, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10082
]
private def group11_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591152960545, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386725, 0, 728117679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 23160460065, 0, 0, 36833743905,
  0, 45423678497, 0, 0, 0, 0, 23160460050, 0, 0,
  36833743890, 0, 45423678482, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36946711653, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45418104440,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1417188129, 0, 0,
  2302108705, 0, 2742440993, 0, 0, 0, 0, 1417188114, 0,
  0, 2302108690, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2844209477, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838631544
]⟩

private def group11_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633116191, group11_pathWords48, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group11_pathWords48.checked 17902633116191 = true from checked_of_cells (cells := group11_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w281, some w1324,
  some w80, some w973, none, none, some w17, some w121, some w15, some w303, none, some w246, some w85, some w993,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w162, some w1626, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w250, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group11_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 32373953569, 36833743905,
  40926266145, 45507494689, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36947060034, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2271560481, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group11_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633370423, group11_pathWords49, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group11_pathWords49.checked 17902633370423 = true from checked_of_cells (cells := group11_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w281, some w1324,
  some w418, some w141, none, none, some w17, some w121, some w15, some w303, none, some w246, none, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1585, some w162, some w1626, none, none, none, none,
  none, some w191, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w1195, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w2067, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w3055, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8450
]
private def group11_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 32373953569, 36833743905,
  41397146657, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36946929444, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507285846, 0, 0,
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
  0, 0, 0, 0, 0, 2268144726, 0, 2844205910, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838839928
]⟩

private def group11_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633435927, group11_pathWords50, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group11_pathWords50.checked 17902633435927 = true from checked_of_cells (cells := group11_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w107, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, some w1324,
  some w80, some w973, none, none, some w17, some w121, some w203, some w1232, none, some w246, some w85, some w993,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w7759, none, none,
  none, some w2425, none, none, none, some w1944, none, none, none, none, none, some w8392,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group11_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36833743905,
  40926266145, 45507494689, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36947060034, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716529, 0, 0, 0, 1702400801, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 1702400786,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group11_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633632311, group11_pathWords51, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group11_pathWords51.checked 17902633632311 = true from checked_of_cells (cells := group11_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w203, some w1232, none, some w246, none, some w456,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w1692, some w896, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w11127, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group11_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650949, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2302104609, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group11_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633697815, group11_pathWords52, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords52.checked 17902633697815 = true from checked_of_cells (cells := group11_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, some w143, none, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, none, some w2920, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, some w3090, some w15745,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, some w15744, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w79, some w41, none, none, some w436, some w121, some w15, some w6907, some w1413, none, some w4613, some w6523,
  none, none, none, some w12782, some w2073, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w156, some w22, some w15111, some w4163, some w1225, some w1131, none, none, none, none,
  none, some w400, some w9250, none, some w282, some w15409, none, none, none, none, none, none,
  some w15110, some w3995, some w15262, some w6172, none, none, none, none, none, none, none, some w15208,
  some w4815, some w15449, none, none, none, none, none, none, none, none, some w15261, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, some w2431, some w14807,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17702, some w25513, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6866
]
private def group11_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 0, 662252714020, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 662252562550, 726677071990, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 726677071480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373937474,
  0, 41390794626, 43914847506, 0, 0, 0, 18541344915, 21783611811, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27793174820, 32366482980, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31717958421, 0, 41390606181, 43914846741, 0, 0, 0,
  0, 0, 0, 32366482470, 36946662438, 39482304630, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36827382375, 41390785127, 45417316967, 0,
  0, 0, 0, 0, 0, 0, 0, 39482304120, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 2557890852, 2838582820, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586924070, 2838582310, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736079497
]⟩

private def group11_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636911191, group11_pathWords53, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords53.checked 17902636911191 = true from checked_of_cells (cells := group11_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, some w85, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2077, none, some w162, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w2216, some w1356, none, none, none, none, none, none, none, some w272,
  some w35, some w7429, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7765,
  none, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group11_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31763109924, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41394907254, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161197601, 0, 0, 0,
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

private def group11_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636913463, group11_pathWords54, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords54.checked 17902636913463 = true from checked_of_cells (cells := group11_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w1994, some w319, none, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w266, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9093,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group11_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18562386339, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36946650708, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164154913, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group11_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636915351, group11_pathWords55, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group11_pathWords55.checked 17902636915351 = true from checked_of_cells (cells := group11_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, none, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, none, some w142,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w266, some w162, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, some w10348, none, none, none, none, none, none, none, some w1468,
  some w35, some w7429, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7765,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group11_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 0, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36946650708, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 45421439094, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161197601, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group11_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636915479, group11_pathWords56, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group11_pathWords56.checked 17902636915479 = true from checked_of_cells (cells := group11_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w266, some w343, some w2218, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w2989, none, none, none, none, none, none,
  some w159, some w23, none, some w1949, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, some w3381, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group11_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36946650708, 41390601812, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 43914846789, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165652, 2586912340, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2838570616, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group11_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636976791, group11_pathWords57, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords57.checked 17902636976791 = true from checked_of_cells (cells := group11_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, none, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, none, some w142,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2077, some w1585, some w162, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w2216, some w5878, none, none, none, none, none, none, none, some w1355,
  some w35, some w7429, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11166, some w14809, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group11_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 0, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31763109924, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41394907254, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 2557882660, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587251752,
  2838909992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group11_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636978967, group11_pathWords58, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group11_pathWords58.checked 17902636978967 = true from checked_of_cells (cells := group11_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w705, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w1483, some w1469, none, none, some w17, some w121, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w165, none, none, none, none,
  none, some w191, some w21, some w1447, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group11_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  40923190305, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group11_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637046295, group11_pathWords59, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group11_pathWords59.checked 17902637046295 = true from checked_of_cells (cells := group11_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells60 : List (Option (WordWitness 10)) := [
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
  none, none, some w156, some w1970, some w352, some w1285, some w343, some w2218, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w1603, none, none, none, none, none, none,
  some w159, some w23, some w2025, some w1949, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, some w6859, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17697, some w17884, none, none, none, none, none, none, none, none,
  none, some w25037
]
private def group11_pathWords60 : PathTable 10 := ⟨#[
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
  27238412580, 32373936724, 36827199060, 41390601812, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390606166, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165652, 2467460692, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912120,
  2838570360, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735888265
]⟩

private def group11_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637499031, group11_pathWords60, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords60.checked 17902637499031 = true from checked_of_cells (cells := group11_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w62, some w659, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1970, none, some w1285, some w343, some w1526, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, some w4611, some w1949, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, some w6062, some w6859, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group11_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27238412580, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 41390601302, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 2301785684, 2467460692, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group11_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637761047, group11_pathWords61, 2, [3, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group11_pathWords61.checked 17902637761047 = true from checked_of_cells (cells := group11_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w107, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w260, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1973, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w203, some w1232, none, some w246, none, some w456,
  none, none, none, none, some w2074, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w1921, some w2399, none, none, none, none,
  none, some w191, some w21, some w2338, some w1922, some w189, none, none, none, none, none, none,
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
private def group11_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249698390, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763630385, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 23207250339, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390606149, 45507351109, 0, 0, 0,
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

private def group11_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637826583, group11_pathWords62, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group11_pathWords62.checked 17902637826583 = true from checked_of_cells (cells := group11_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, some w1286,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, some w1387, none, some w85, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w1577, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w192, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w3513, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w14839,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group11_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36946859553,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373949794,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023371809,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2843956772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group11_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641105719, group11_pathWords63, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group11_pathWords63.checked 17902641105719 = true from checked_of_cells (cells := group11_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch91 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group11_seed0, group11_seed1, group11_seed2, group11_seed3, group11_seed4, group11_seed5, group11_seed6, group11_seed7, group11_seed8, group11_seed9, group11_seed10, group11_seed11, group11_seed12, group11_seed13, group11_seed14, group11_seed15, group11_seed16, group11_seed17, group11_seed18, group11_seed19, group11_seed20, group11_seed21, group11_seed22, group11_seed23, group11_seed24, group11_seed25, group11_seed26, group11_seed27, group11_seed28, group11_seed29, group11_seed30, group11_seed31, group11_seed32, group11_seed33, group11_seed34, group11_seed35, group11_seed36, group11_seed37, group11_seed38, group11_seed39, group11_seed40, group11_seed41, group11_seed42, group11_seed43, group11_seed44, group11_seed45, group11_seed46, group11_seed47, group11_seed48, group11_seed49, group11_seed50, group11_seed51, group11_seed52, group11_seed53, group11_seed54, group11_seed55, group11_seed56, group11_seed57, group11_seed58, group11_seed59, group11_seed60, group11_seed61, group11_seed62, group11_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group12_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, none, some w38, some w847, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, none, some w3884, some w15751, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, none, none,
  none, none, none, none, none, none, none, some w1957, none, some w10476, none, none,
  none, none, none, none, none, none, some w1958, some w15744, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8496, some w1690, none,
  some w1298, some w283, none, none, some w436, some w121, some w15, some w6907, some w1413, none, some w2817, some w29786,
  none, none, none, some w12782, some w2073, none, none, none, some w16, some w1251, none, none,
  none, none, some w156, some w22, some w15111, some w4163, some w15267, some w4178, none, none, none, none,
  none, some w400, some w21, none, some w7408, some w29784, none, none, none, none, none, none,
  some w15110, some w3995, none, some w10356, none, none, none, none, none, none, none, some w15208,
  some w10265, some w15449, none, none, none, none, none, none, none, none, some w15261, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w10084, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w14807,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group12_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 0, 662372241700, 726796751140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 728048681575, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 726677071480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792712785, 32373941329, 0,
  39601984545, 43896951841, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373937474,
  0, 41398265106, 45424796946, 0, 0, 0, 18541344915, 21783611811, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27793174820, 32366482980, 36946662948, 39601983780, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41398264341, 45424796181, 0, 0, 0,
  0, 0, 0, 32366482470, 36946662438, 0, 45503042598, 0, 0,
  0, 0, 0, 0, 0, 36827382375, 40853914215, 45417316967, 0,
  0, 0, 0, 0, 0, 0, 0, 39482304120, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2839049761, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2838582820, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group12_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641105495, group12_pathWords0, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group12_pathWords0.checked 17902641105495 = true from checked_of_cells (cells := group12_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, some w85, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  none, none, none, none, none, some w244, none, none, none, some w1498, none, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1051
]
private def group12_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222244
]⟩

private def group12_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641107767, group12_pathWords1, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group12_pathWords1.checked 17902641107767 = true from checked_of_cells (cells := group12_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w15, none, some w254, none, some w267, some w1852,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w266, some w1555, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group12_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36946650708, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group12_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641109655, group12_pathWords2, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group12_pathWords2.checked 17902641109655 = true from checked_of_cells (cells := group12_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, none, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, some w267, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w266, some w162, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w192, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w10004, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group12_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 0, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 41398265154, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36946650708, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2022921249,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group12_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641109783, group12_pathWords3, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords3.checked 17902641109783 = true from checked_of_cells (cells := group12_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1575,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w522, none, some w277, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1585, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2662
]
private def group12_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946929441,
  39601984545, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2743559460
]⟩

private def group12_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641169303, group12_pathWords4, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group12_pathWords4.checked 17902641169303 = true from checked_of_cells (cells := group12_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w266, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, some w284, some w1577, some w6527, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w2661, none, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w2285, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group12_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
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
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36946650708, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309165652, 0, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group12_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641171095, group12_pathWords5, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group12_pathWords5.checked 17902641171095 = true from checked_of_cells (cells := group12_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w107, some w38, some w750, none, none,
  some w26, some w2, some w285, some w477, none, some w473, some w354, some w3451, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w1482, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w3991, some w4601, some w142,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, none, none, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, some w4978
]
private def group12_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  40860275745, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36833743890, 40860275730, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2843956242
]⟩

private def group12_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641234719, group12_pathWords6, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group12_pathWords6.checked 17902641234719 = true from checked_of_cells (cells := group12_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w107, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, some w1324,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, none, some w246, some w85, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w772, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group12_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 591152960545, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36833743905,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36947060034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891361, 2844210209, 0, 0, 0, 0, 0, 0,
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

private def group12_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641234743, group12_pathWords7, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group12_pathWords7.checked 17902641234743 = true from checked_of_cells (cells := group12_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, none, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w1555, some w6186, none, none, none, none,
  none, some w146, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, some w515, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, none, none, some w2874, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group12_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 0, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 41398265124, 45503440164, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 2023371044, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 0, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group12_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641236631, group12_pathWords8, 3, [3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group12_pathWords8.checked 17902641236631 = true from checked_of_cells (cells := group12_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w1482, some w141, none, none, some w17, some w121, some w15, some w373, none, some w246, some w267, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w1447, some w1577, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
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
private def group12_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  40860275745, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group12_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641236759, group12_pathWords9, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords9.checked 17902641236759 = true from checked_of_cells (cells := group12_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w107, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1313, some w188,
  some w80, some w3073, none, none, some w17, some w121, some w15, none, some w254, some w246, some w85, some w204,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group12_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 591152960545, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32366810145, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557883425, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group12_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641238583, group12_pathWords10, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group12_pathWords10.checked 17902641238583 = true from checked_of_cells (cells := group12_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1483, some w1404, none, none, some w17, some w121, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w1388, some w1555, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, some w2426, none, none, none, some w642,
  none, none, none, none, none, some w9114, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group12_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36947060004, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 1737044260, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1737044261, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group12_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641238679, group12_pathWords11, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group12_pathWords11.checked 17902641238679 = true from checked_of_cells (cells := group12_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w477, some w422, some w473, some w354, some w2472, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w2252, some w1503, some w1902,
  some w2344, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w607, some w3410, some w142,
  none, none, none, none, none, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, some w684, some w546, none, none, none, none,
  none, some w773, some w86, none, some w564, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w14599, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, none, some w2383, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group12_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 517983327250, 591152960530,
  662372242450, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27793175873, 32373957953, 36947060033,
  41398265153, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  2022921234, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group12_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641238799, group12_pathWords12, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group12_pathWords12.checked 17902641238799 = true from checked_of_cells (cells := group12_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w107, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, some w246, some w267, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w10004, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w926, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591152960545, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2022921249,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641238807, group12_pathWords13, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group12_pathWords13.checked 17902641238807 = true from checked_of_cells (cells := group12_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1483, some w1404, none, none, some w17, some w121, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w165, none, none, none, none,
  none, some w191, some w21, some w1447, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6059, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group12_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2268484641, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group12_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641240599, group12_pathWords14, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group12_pathWords14.checked 17902641240599 = true from checked_of_cells (cells := group12_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, some w38, some w750, none, none,
  some w26, some w2, some w136, none, none, some w473, some w354, some w3451, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, some w5634, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w1324,
  some w1482, some w1469, none, none, none, none, none, none, none, some w3991, some w4601, some w3859,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1768, some w10345,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, some w5214, some w6408, some w545, none, none, none, none, none, none,
  none, some w12559, some w17611, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24550, some w10063, none, none, none, none, none, none, none, none,
  none, some w7814
]
private def group12_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 728117679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36833743905,
  40860275745, 45423678497, 0, 0, 0, 0, 0, 0, 0,
  36833743890, 40860275730, 45423678482, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 45418104440,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  2205570081, 2474005537, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 2205570066, 2474005522, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468431480,
  2736866936, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩

private def group12_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641242655, group12_pathWords15, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group12_pathWords15.checked 17902641242655 = true from checked_of_cells (cells := group12_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w1313, some w188,
  some w1483, some w1404, none, none, some w17, some w121, some w1412, none, some w254, some w246, some w267, some w1695,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w871, some w160, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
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
private def group12_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32366810145, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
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

private def group12_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641246743, group12_pathWords16, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords16.checked 17902641246743 = true from checked_of_cells (cells := group12_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w522, none, some w277, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w1555, some w6186, none, none, none, none,
  none, some w146, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w5214, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14647, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group12_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 41398265124, 45503440164, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2205570081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2302108964, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group12_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641300119, group12_pathWords17, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group12_pathWords17.checked 17902641300119 = true from checked_of_cells (cells := group12_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w1482, some w141, none, none, some w17, some w121, some w15, some w373, none, some w246, some w267, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w1195, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2067, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17714, some w8450, none, none, none, none, none, none, none, none,
  none, some w11191
]
private def group12_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  40860275745, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309182497, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587181688,
  2838839928, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740201353
]⟩

private def group12_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641300247, group12_pathWords18, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group12_pathWords18.checked 17902641300247 = true from checked_of_cells (cells := group12_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w2220, none, none, none, none,
  none, some w191, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w5214, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12589, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group12_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2205570081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309191204, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group12_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641302039, group12_pathWords19, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group12_pathWords19.checked 17902641302039 = true from checked_of_cells (cells := group12_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1313, some w188,
  some w1483, some w1404, none, none, some w17, some w121, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3131, some w6059, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24373, none, some w25529, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group12_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366810145, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2016826401,
  2268484641, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302039079, 0, 2838909991,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group12_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641304087, group12_pathWords20, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group12_pathWords20.checked 17902641304087 = true from checked_of_cells (cells := group12_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1362, some w84, none, none, some w38, some w847, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, some w252,
  none, some w1611, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w150, some w116, some w7856, some w1216, none, none,
  some w1298, some w283, none, none, some w17, some w121, some w7855, some w1232, none, none, some w267, some w1852,
  none, none, none, none, some w3056, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1481, some w266, none, some w2220, none, none, none, none,
  none, some w191, some w21, some w2813, some w1577, some w6527, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w6480,
  some w4600, some w7426, none, none, none, none, none, none, none, none, some w7386, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, some w631, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4753, none, some w14837, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group12_pathWords21 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 370567389985, 434991899425, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442793505, 18630611745, 23160460065, 27186991905, 0, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23160460050, 27186991890, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 23123691939, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 0, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650693, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 40853726535, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 2309165637, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639, 0, 2843939399,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group12_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641375767, group12_pathWords21, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group12_pathWords21.checked 17902641375767 = true from checked_of_cells (cells := group12_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w107, some w38, some w750, none, none,
  some w26, some w2, some w285, some w83, none, some w473, some w354, some w3451, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w4439, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w1324,
  some w1482, some w1469, none, none, none, none, none, none, none, some w3991, some w4601, some w3859,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, some w5214, some w6408, some w545, none, none, none, none, none, none,
  none, some w12559, some w17611, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070, some w10082, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group12_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36833743905,
  40860275745, 45423678497, 0, 0, 0, 0, 0, 0, 0,
  36833743890, 40860275730, 45423678482, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  2205570081, 2474005537, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 2205570066, 2474005522, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304,
  2838631544, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group12_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641496607, group12_pathWords22, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group12_pathWords22.checked 17902641496607 = true from checked_of_cells (cells := group12_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w107, some w38, some w750, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, some w252,
  none, some w1611, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w150, some w116, some w202, some w1216, none, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w203, some w1232, none, some w246, some w267, some w2221,
  none, none, none, none, some w3056, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w2220, none, none, none, none,
  none, some w191, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w6480,
  some w4600, some w7426, none, none, none, none, none, none, none, none, some w7386, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5214, some w6408, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group12_pathWords23 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 23123691939, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 40853726535, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2205570081, 2474005537, 2742440993, 0, 0, 0, 0, 0, 0,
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

private def group12_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641498647, group12_pathWords23, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group12_pathWords23.checked 17902641498647 = true from checked_of_cells (cells := group12_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells24 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w522, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, some w352, some w1285, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, some w2661, none, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w3136, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17884
]
private def group12_pathWords24 : PathTable 10 := ⟨#[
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
  0, 41398265154, 45424796994, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 32373936724, 36827199060, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 2309165652, 0, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2843939414, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570360
]⟩

private def group12_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641693335, group12_pathWords24, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group12_pathWords24.checked 17902641693335 = true from checked_of_cells (cells := group12_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w281, some w1575,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w303, none, none, some w267, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1585, some w162, some w1626, none, none, none, none,
  none, some w191, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w2425, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group12_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 32373953569, 36946929441,
  39601984545, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36946929444, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1702400801, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group12_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641693463, group12_pathWords25, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group12_pathWords25.checked 17902641693463 = true from checked_of_cells (cells := group12_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w281, some w1324,
  some w1482, some w141, none, none, some w17, some w121, some w15, some w303, none, some w246, some w267, some w142,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w162, some w1626, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w2067, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group12_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 32373953569, 36833743905,
  40860275745, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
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
  2735883640
]⟩

private def group12_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641758999, group12_pathWords26, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group12_pathWords26.checked 17902641758999 = true from checked_of_cells (cells := group12_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, some w302, none, some w1324,
  none, some w1469, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1970, none, some w1285, none, some w1526, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w2425, none, some w5214, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, some w9130, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group12_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 27238441761, 0, 36833743905,
  0, 45423678497, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27238412580, 0, 36827199060, 0, 45417133652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1702400801, 0,
  2205570081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 2199025236, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group12_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902641824279, group12_pathWords27, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group12_pathWords27.checked 17902641824279 = true from checked_of_cells (cells := group12_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w1994, some w319, none, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w266, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, none, some w1577, some w6527, none, none, none, none, none, none,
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
  none, some w1231
]
private def group12_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18562386339, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36946650708, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41398264389, 45424796229, 0, 0, 0,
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
  0, 2735892361
]⟩

private def group12_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645299863, group12_pathWords28, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group12_pathWords28.checked 17902645299863 = true from checked_of_cells (cells := group12_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w15, none, some w254, none, some w267, some w1852,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, none, some w1555, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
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
private def group12_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 0, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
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

private def group12_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645301911, group12_pathWords29, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group12_pathWords29.checked 17902645301911 = true from checked_of_cells (cells := group12_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w15, none, some w254, none, some w267, some w1852,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1345, some w165, none, none, none, none,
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
private def group12_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 39479440980, 45507555620, 0, 0, 0, 0,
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

private def group12_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645303831, group12_pathWords30, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group12_pathWords30.checked 17902645303831 = true from checked_of_cells (cells := group12_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, some w730, none, some w624, none, some w354, some w2405, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  some w3005, some w19934, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w1224, some w5003, none, some w2815, some w771,
  none, none, none, some w2534, some w5242, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w6124, some w1109, some w4816, some w19225, none, none, none, none,
  none, some w773, some w86, none, some w18813, some w5290, none, none, none, none, none, none,
  some w832, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5772, none, some w398, some w14810, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12632, some w6431, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group12_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 726697206085, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 31763544450,
  0, 39601984530, 43896951826, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366532180, 36946712148, 41392043540, 45418575380, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39502438725, 43797406021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221506, 0, 2557891602, 2839049746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2587369831, 2843943271,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group12_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645298703, group12_pathWords31, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group12_pathWords31.checked 17902645298703 = true from checked_of_cells (cells := group12_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w62, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1973, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1285, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w200,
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
private def group12_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 662249698900, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763630385, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36827199060, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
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

private def group12_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645363351, group12_pathWords32, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group12_pathWords32.checked 17902645363351 = true from checked_of_cells (cells := group12_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1575,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2077, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w284, some w282, some w2127, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w272,
  some w170, some w1389, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w10083,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11192
]
private def group12_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946929441,
  39601984545, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31763109924, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390606181, 45503031141, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2838849316, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740351625
]⟩

private def group12_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645363479, group12_pathWords33, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group12_pathWords33.checked 17902645363479 = true from checked_of_cells (cells := group12_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1973, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w7959, some w2220, none, none, none, none,
  none, some w191, some w21, some w284, some w1577, some w6527, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w272,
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
private def group12_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763630385, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 41398249044, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45503030358, 0, 0,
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

private def group12_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645365271, group12_pathWords34, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group12_pathWords34.checked 17902645365271 = true from checked_of_cells (cells := group12_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w15, none, some w254, none, some w267, some w1852,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w7334, some w1285, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w5870,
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
private def group12_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 30745966164, 36827199060, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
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

private def group12_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645367319, group12_pathWords35, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group12_pathWords35.checked 17902645367319 = true from checked_of_cells (cells := group12_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w1482, some w141, none, none, some w17, some w121, some w15, some w373, none, some w246, some w267, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2077, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w1389, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w10004, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w3815, none, none, none, none,
  none, none, none, none, none, some w12723
]
private def group12_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  40860275745, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31763109924, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2022921249,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843886903
]⟩

private def group12_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645429015, group12_pathWords36, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords36.checked 17902645429015 = true from checked_of_cells (cells := group12_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, some w1324,
  some w1482, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w2220, none, none, none, none,
  none, some w191, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5214, some w6408, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17612, some w7286, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group12_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 36833743905,
  40860275745, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2205570081, 2474005537, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2474005544,
  2742441000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group12_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645430807, group12_pathWords37, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords37.checked 17902645430807 = true from checked_of_cells (cells := group12_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w1483, some w1404, none, none, some w17, some w121, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1921, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w4625, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6059, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11166, some w14809, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group12_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40837019220, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2268484641, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587251752,
  2838909992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group12_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902645432855, group12_pathWords38, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group12_pathWords38.checked 17902645432855 = true from checked_of_cells (cells := group12_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, some w132, none, some w13428, some w32819, none, none,
  some w26, some w2, none, some w600, some w131, none, some w13423, some w579, none, none, none, some w476,
  none, none, some w11685, none, none, some w56, none, none, none, none, some w27, some w109,
  some w3186, none, some w3439, some w3888, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, some w3198, some w19925,
  none, none, none, none, none, none, none, some w39, none, some w32622, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, some w1116, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1873, some w29392, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7782, none, none, some w3132, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17645, some w17939, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7813
]
private def group12_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 508224447265, 0, 662269491265,
  726694000705, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508224447250, 0,
  662251796050, 702637560850, 0, 0, 0, 279800416675, 0, 0, 508183218595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508183161220, 0, 662249498500, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249490550, 726673999990, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702634075495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41391573110, 43914629718, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044500, 0, 0, 2557891092, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554409558, 2844004950, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887497
]⟩

private def group12_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649492111, group12_pathWords39, 2, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group12_pathWords39.checked 17902649492111 = true from checked_of_cells (cells := group12_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w13, none, none,
  none, some w2, some w136, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w245, some w1108, some w188,
  some w80, some w1275, none, none, some w17, some w121, some w1412, some w258, some w1157, none, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w376,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w2325, none, none, none, none, some w10096, none, none, none, none, some w4307, none,
  none, none, none, some w25707, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group12_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27188110113, 31764026145, 36946990113,
  40926266145, 45507560225, 0, 0, 15729124674, 18630611730, 22657143570, 27188110098, 31764026130,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1450722081, 0, 0,
  0, 0, 2844025633, 0, 0, 0, 0, 1450722066, 0,
  0, 0, 0, 2844025618, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group12_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649504311, group12_pathWords40, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group12_pathWords40.checked 17902649504311 = true from checked_of_cells (cells := group12_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells41 : List (Option (WordWitness 10)) := [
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
  none, some w4966, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group12_pathWords41 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 1699246881, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group12_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649688599, group12_pathWords41, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group12_pathWords41.checked 17902649688599 = true from checked_of_cells (cells := group12_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells42 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w3952, none, none, none, none, some w244, none, none, none, none, some w6045, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12704
]
private def group12_pathWords42 : PathTable 10 := ⟨#[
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
  0, 0, 0, 611883569, 0, 0, 1418158881, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 1418158866, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2838919237
]⟩

private def group12_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649758231, group12_pathWords42, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group12_pathWords42.checked 17902649758231 = true from checked_of_cells (cells := group12_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w132, none, some w19799, some w117, none, none,
  none, some w2, none, some w661, some w131, none, some w15685, some w32812, none, none, none, some w1026,
  none, none, some w15573, none, none, some w0, none, none, none, none, some w7, some w344,
  some w10408, none, some w10450, some w5917, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w8728, some w32818,
  none, none, none, none, none, none, none, some w6, none, some w32624, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, some w1225, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w882, some w29394, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, some w2431, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17646, some w25698, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12656
]
private def group12_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508224447265, 0, 662268573265,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 508224447250, 0,
  662252714050, 726677223490, 0, 0, 0, 283826948515, 0, 0, 508167489955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508167432580, 0, 662265227140, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662265219190, 726689728630, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 702634136935, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390590070, 43914633558, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 2557890852, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554474838, 2844008790, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736870537
]⟩

private def group12_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902649492055, group12_pathWords43, 2, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group12_pathWords43.checked 17902649492055 = true from checked_of_cells (cells := group12_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells44 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, some w631, some w17606, some w14752, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group12_pathWords44 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 2309165637, 2467465029, 2735900485, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group12_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902653948439, group12_pathWords44, 3, [4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group12_pathWords44.checked 17902653948439 = true from checked_of_cells (cells := group12_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, some w38, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w188,
  some w80, some w1750, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w85, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w882, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w1796, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, some w4544, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4121, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group12_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36946990113,
  40926266145, 45504357153, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 40926266130, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 2554684193, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882949, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group12_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902657884727, group12_pathWords45, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group12_pathWords45.checked 17902657884727 = true from checked_of_cells (cells := group12_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, some w38, some w847, none, none,
  some w26, some w2, some w136, none, some w131, none, some w354, some w2405, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w1319, none, none, none,
  some w1298, some w283, none, none, none, none, some w1412, none, none, none, some w2815, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6936, some w13244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  some w2203, none, none, none, some w193, some w4552, none, none, none, none, some w5481, none,
  none, none, some w398, some w10073, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6862, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7814
]
private def group12_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 662372242465,
  726796751905, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508224447250, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 22657143585, 0, 0, 0,
  39601984545, 43896951841, 0, 0, 0, 0, 22657143570, 0, 0,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 39494911845, 45503091813, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 1416069921, 0, 0,
  0, 2557891617, 2743559201, 0, 0, 0, 0, 1416069906, 0,
  0, 0, 2557891602, 2743559186, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587391557, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩

private def group12_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902657888799, group12_pathWords46, 2, [0, 1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group12_pathWords46.checked 17902657888799 = true from checked_of_cells (cells := group12_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, some w38, some w13, none, none,
  none, some w2, some w136, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w1319, none, some w1108, none,
  none, some w1275, none, none, none, none, some w1412, none, some w1157, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, none, some w7430, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  some w2325, none, some w2737, none, none, some w4552, none, none, none, none, some w4307, none,
  some w6396, none, none, some w8466, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3965
]
private def group12_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 22657143585, 0, 31764026145, 0,
  0, 45507560225, 0, 0, 0, 0, 22657143570, 0, 31764026130,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 45503030373, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 1450722081, 0, 1985250081,
  0, 0, 2743559201, 0, 0, 0, 0, 1450722066, 0,
  1985250066, 0, 0, 2844222514, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570087
]⟩

private def group12_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902657888823, group12_pathWords47, 2, [0, 1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group12_pathWords47.checked 17902657888823 = true from checked_of_cells (cells := group12_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, some w38, some w847, none, none,
  some w26, some w2, some w1300, some w83, some w131, none, some w354, some w2405, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w650, some w4439, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w6448, none, none, none,
  some w1298, some w283, none, none, none, none, some w6447, none, none, none, some w2815, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7393, some w10346, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  some w8385, none, none, none, some w193, some w12706, none, none, none, none, some w11073, none,
  none, none, some w398, some w17894, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24551, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group12_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 662372242465,
  726796751905, 0, 0, 251665994770, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 23207645985, 0, 0, 0,
  39601984545, 43896951841, 0, 0, 0, 0, 23207645970, 0, 0,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40854701925, 45418104677, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 1450476321, 0, 0,
  0, 2557891617, 2839049249, 0, 0, 0, 0, 1450476306, 0,
  0, 0, 2557891602, 2839049234, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2468431717, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group12_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902658142751, group12_pathWords48, 2, [0, 1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group12_pathWords48.checked 17902658142751 = true from checked_of_cells (cells := group12_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w884, some w440, none, none, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w112, none, none, some w5917, none, none, none, none, none, some w1800, none, none,
  none, none, none, none, none, none, none, none, some w2908, none, some w32138, some w32823,
  none, none, none, none, none, none, none, some w2914, none, none, none, none,
  none, none, none, none, none, none, some w2921, some w19936, none, none, none, none,
  none, none, none, none, none, some w2924, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, some w116, none, some w3270, none, none,
  none, some w41, none, none, none, some w121, none, some w18351, none, none, none, some w6523,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, none, none, none, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w19222, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, some w1895, none, none, none, some w1538, none, none, none, some w2064, none, some w5209,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, none, some w17818,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17888
]
private def group12_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690801745, 508292641825, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508292641060, 0, 0, 702637560100, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983183190, 0, 662299564150, 726724073590, 0, 0, 0,
  0, 0, 0, 0, 591149536615, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662299563640, 726724073080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701188368265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 18630611745, 0, 27256304673, 0, 0,
  0, 45507564577, 0, 0, 0, 18630611730, 0, 27792721170, 0,
  0, 0, 43914847506, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 0, 0, 0, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45418109046, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 1736786721, 0,
  0, 0, 2844082977, 0, 0, 0, 1166648082, 0, 1736786706,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 0, 2744668452, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838765910
]⟩

private def group12_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666269303, group12_pathWords49, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords49.checked 17902666269303 = true from checked_of_cells (cells := group12_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w2002, some w2907, some w107, none, some w117, none, none,
  some w26, some w2, some w285, some w6982, some w2834, some w473, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, some w7023, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w15022, some w275, some w1324,
  some w418, some w2153, none, none, some w613, some w121, some w15, some w26810, some w289, some w3991, some w1091, some w2173,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w986, some w8509, none, some w8572, some w13256, none, none, none, none,
  none, some w773, some w86, none, none, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w2606, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, some w1418
]
private def group12_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 443364693025, 508292641345, 591152960545, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 443364693010, 508292641090, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 728087605780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27709166625, 31768290081, 36833743905,
  41397146657, 45505475361, 0, 0, 15442793490, 18630611730, 23211909906, 27709166610, 31768290066,
  36833743890, 41397146642, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27256304148, 31768261140, 0, 40892838420, 45505475348, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2742440978
]⟩

private def group12_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902666400287, group12_pathWords50, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group12_pathWords50.checked 17902666400287 = true from checked_of_cells (cells := group12_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w78, some w387, some w440, none, none, some w13, none, none,
  none, some w382, none, some w386, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w559, some w6227,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, some w3096, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w8467, some w150, some w9210, some w202, some w6903, some w2254, none,
  some w80, some w973, none, none, some w17, some w9209, some w203, some w7325, some w2253, none, some w85, some w993,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w156, some w10150, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w23, some w5567, some w15446, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w13070, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, some w23330, none, none,
  none, some w1895, none, none, none, some w1538, none, none, none, none, none, some w5209,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group12_pathWords51 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371390559265, 443548279585, 508292641825, 0, 0,
  728121033505, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249437270, 726673946710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 726673946200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787771185, 15442793505, 19165385505, 22675039009, 27721765665, 31231419169, 0,
  40926266145, 45507494689, 0, 0, 15729124674, 19165385490, 22675038994, 27721765650, 31231419154,
  0, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27741729060, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589782, 45417121622, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479178840, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611682609, 0, 0, 0, 1736786721, 0,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 1736786706,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group12_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902667055671, group12_pathWords51, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group12_pathWords51.checked 17902667055671 = true from checked_of_cells (cells := group12_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w440, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w3270, some w275, none,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, some w289, none, some w85, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2216, some w1356, none, none, none, none, none, none, none, some w272,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w772, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group12_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 508292641825, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27256304673, 31768290081, 0,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31768290066,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41394907254, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2557891361, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group12_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902670463799, group12_pathWords52, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group12_pathWords52.checked 17902670463799 = true from checked_of_cells (cells := group12_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w275, none,
  some w1905, some w141, none, none, some w17, some w121, some w15, some w373, some w289, none, none, some w142,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w406, some w1705, none, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w159, some w23, some w2216, some w10348, none, none, none, none, none, none, none, some w200,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, none, none, none, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3815
]
private def group12_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31768290081, 0,
  41395058721, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41394907254, 45421439094, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 0, 0, 0, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843874134
]⟩

private def group12_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902670463895, group12_pathWords53, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group12_pathWords53.checked 17902670463895 = true from checked_of_cells (cells := group12_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w440, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, some w3270, some w275, none,
  none, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, some w1705, none, none, some w6965, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w159, none, none, some w192, none, none, none, none, none, none, none, none,
  none, some w1184, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1895, some w11101, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, some w9119, none, none, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17461, none, none, some w3136, none, none, none, none,
  none, none, none, none, none, some w8449
]
private def group12_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 508292641825, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 27256304673, 31768290081, 0,
  0, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 31768260900, 0, 0, 45424796964, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1736786721, 1985516321,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 1985491236, 0, 0, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022904406, 0, 0, 2843939414, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570343
]⟩

private def group12_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674657975, group12_pathWords54, 2, [0, 3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords54.checked 17902674657975 = true from checked_of_cells (cells := group12_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, some w38, some w847, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w112, none, some w3884, some w15751, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, some w8496, none, none,
  some w1298, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, none, none, some w15267, some w4178, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4371, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1411, none, none, some w193, some w6424, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, some w2431, some w25533,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w6878, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group12_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508292641060, 0, 662372241700, 726796751140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 27792712785, 0, 0,
  39601984545, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 0, 0, 39601983780, 43896951076, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41391577206, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1703519009, 0,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 2557890852, 2839040292, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843943254, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group12_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674657879, group12_pathWords55, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords55.checked 17902674657879 = true from checked_of_cells (cells := group12_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w2907, none, some w38, some w847, none, none,
  some w26, some w2, some w285, some w477, some w2834, none, some w354, some w2405, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, some w1464, none, none,
  some w1298, some w141, none, none, none, none, none, some w3831, none, none, some w2815, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11466, some w679, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, some w1411, none, none, some w772, some w2070, none, none, none, none, none, some w3052,
  none, none, some w1615, some w4978, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group12_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 508292641345, 0, 662372242465,
  726796751905, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 508292641090, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 27792725025, 0, 0,
  39601984545, 45507564321, 0, 0, 0, 0, 0, 27792725010, 0,
  0, 39601984530, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 39494899830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 1703519009, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 1703518994,
  0, 0, 2557891346, 2843956242, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553418838, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group12_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674658079, group12_pathWords56, 2, [0, 1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords56.checked 17902674658079 = true from checked_of_cells (cells := group12_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1543, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w757, some w7506, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w5803, some w275, none,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, some w289, none, some w267, some w1852,
  none, none, none, some w1994, some w319, none, some w3659, none, some w16, some w176, none, none,
  none, none, some w156, some w406, some w1705, some w266, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, none, some w1577, some w6527, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w192, none, none, none, none, none, none, none, some w200,
  some w13142, some w19230, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, some w12596, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14716, some w17893, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group12_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 507415927345, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249568340, 726674077780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 26379590193, 31768290081, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 41398265154, 45424796994, 0, 0, 0, 18562386339, 22588918179, 0,
  31713495459, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36946650708, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41398125159, 45424656999, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 2475124004, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2587382822, 2839041062, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group12_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674659991, group12_pathWords57, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group12_pathWords57.checked 17902674659991 = true from checked_of_cells (cells := group12_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells58 : List (Option (WordWitness 10)) := [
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
  none, some w1411, none, none, some w5497, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group12_pathWords58 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2555802401, 2742440993, 0, 0, 0, 0, 0, 0,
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

private def group12_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674788887, group12_pathWords58, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group12_pathWords58.checked 17902674788887 = true from checked_of_cells (cells := group12_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w296, some w387, some w2907, none, some w38, some w847, none, none,
  some w26, some w382, some w285, some w386, some w2834, none, some w354, some w2405, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w4439, none, none, none, none, none, none, some w34, none, some w5356, some w15747,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w5355, some w15746, none, none, none, none,
  none, none, none, none, none, some w5631, none, none, none, none, none, none,
  none, none, none, none, none, some w8467, none, none, none, some w6903, none, none,
  some w1298, some w283, none, none, none, none, none, some w7325, none, none, some w2815, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w18808, some w679, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10319, none, none,
  none, none, none, none, none, none, none, none, none, some w23331, none, none,
  none, some w7258, none, none, some w193, some w6424, none, none, none, none, none, some w23872,
  none, none, some w398, some w12705, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group12_pathWords59 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371390558785, 443548279585, 508292641345, 0, 662372242465,
  726796751905, 0, 0, 251665994770, 306646197010, 371390558530, 443548279570, 508292641090, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265165910, 726689675350, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265165400, 726689674840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637996425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787771185, 0, 0, 0, 27721765665, 0, 0,
  39601984545, 43896951841, 0, 0, 0, 0, 0, 27721765650, 0,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 39494907990, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776435593, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611735601, 0, 0, 0, 1732608801, 0,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 1732608786,
  0, 0, 2557891602, 2839041042, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553418838, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group12_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674919967, group12_pathWords59, 2, [0, 1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords59.checked 17902674919967 = true from checked_of_cells (cells := group12_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w1823, some w1, some w383, some w1207, some w387, some w1543, none, some w38, some w847, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w7506, none, none, none, none, none, some w4, none, some w252,
  none, some w1611, none, none, none, none, none, none, some w1004, none, some w559, some w6227,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w722, some w5098, none, none, none, none,
  none, none, none, none, none, some w1545, none, none, none, none, none, none,
  none, none, none, none, none, some w25826, some w150, some w9210, some w202, some w6903, some w2254, none,
  some w1298, some w283, none, none, some w17, some w9209, some w203, some w7325, some w2253, none, some w267, some w1852,
  none, none, none, none, some w3056, none, some w3659, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, some w266, some w7935, some w2220, none, none, none, none,
  none, some w191, some w21, some w9303, some w1577, some w6527, none, none, none, none, none, none,
  some w27106, some w23, some w13071, some w192, none, none, none, none, none, none, none, some w6480,
  some w28809, some w29780, none, none, none, none, none, none, none, none, some w28302, some w15379,
  none, none, none, none, none, none, none, none, none, some w19096, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7258, none, none, some w193, some w6424, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14716, some w17893, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group12_pathWords60 : PathTable 10 := ⟨#[
  0, 165160720945, 251665994785, 306646197025, 369979071025, 443548279585, 507415927345, 0, 662372242465,
  726796751905, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 726674077780, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 499702706470, 0, 662249437270, 726673946710, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249567320, 726674076760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388427145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10322544945, 15442793505, 19165385505, 22675039009, 27721765665, 31231419169, 0,
  39601984545, 43896951841, 0, 0, 15729124674, 19165385490, 22675038994, 27721765650, 31231419154,
  0, 41398265154, 45424796994, 0, 0, 0, 0, 23123691939, 0,
  31713495459, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 36946650708, 39479310420, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827195205, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 31231389990, 36946650198, 39479179350, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 41398133319, 45424665159, 0,
  0, 0, 0, 0, 0, 0, 0, 39479309400, 43774276696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795301769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732608801, 0,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2587382822, 2839041062, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group12_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902674922007, group12_pathWords60, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group12_pathWords60.checked 17902674922007 = true from checked_of_cells (cells := group12_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w275, none,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w373, some w289, none, some w267, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2216, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w1389, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group12_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31768290081, 0,
  39601984545, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31768290066,
  0, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41394907254, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group12_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902678852375, group12_pathWords61, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords61.checked 17902678852375 = true from checked_of_cells (cells := group12_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w1301, some w387, some w132, none, none, some w117, none, none,
  some w26, some w382, some w1300, some w386, some w131, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, some w5356, some w15747,
  none, none, none, none, none, none, none, some w39, some w5908, some w19931, none, none,
  none, none, none, none, none, none, some w5355, some w15746, none, none, none, none,
  none, none, none, none, none, some w5631, none, none, none, none, none, none,
  none, none, none, none, none, some w8467, none, none, none, some w6903, some w1108, none,
  none, some w41, none, none, none, none, none, some w7325, some w1157, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w832, none, none, some w19221, none, none, none, none, none, none, none, none,
  none, some w795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, some w9985, some w23969, none, none, some w4977, none, none, none, none, none, some w11082,
  some w23968, none, none, some w6873, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14598, none, none, some w2383, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group12_pathWords62 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371322364705, 443548279585, 508224447265, 0, 0,
  702637560865, 0, 0, 251665994770, 306646197010, 371322364690, 443548279570, 508224447250, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265165910, 726689675350, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 726689678695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265165400, 726689674840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637996425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787771185, 0, 0, 0, 27721765665, 31764026145, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 27721765650, 31764026130,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 0, 0, 45418104918, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 1699255073, 1951961889,
  0, 0, 2744669217, 0, 0, 0, 0, 0, 1699255058,
  1951961874, 0, 0, 2744669202, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022904918, 0, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group12_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902683308575, group12_pathWords62, 2, [0, 1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords62.checked 17902683308575 = true from checked_of_cells (cells := group12_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w1301, some w387, some w132, none, none, some w13, none, none,
  none, some w382, some w1300, some w386, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, some w559, some w6227,
  none, none, none, none, none, none, none, some w6, some w2617, some w11770, none, none,
  none, none, none, none, none, none, some w495, some w3096, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w8467, none, none, none, some w6903, some w1108, none,
  none, some w41, none, none, none, none, none, some w7325, some w1157, none, none, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, none, none, some w13218, none, none, none, none, none, none, none, none,
  none, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, some w1895, some w11100, none, none, some w1538, none, none, none, none, none, some w5209,
  some w12539, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, none, none, some w926, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords63 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371322364705, 443548279585, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 306646197010, 371322364690, 443548279570, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 726673946710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 726673950055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 726673946200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787771185, 0, 0, 0, 27721765665, 31764026145, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 27721765650, 31764026130,
  0, 0, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 0, 0, 45417121878, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 1736786721, 1985495841,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 1736786706,
  1985495826, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 0, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902683308599, group12_pathWords63, 2, [0, 1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords63.checked 17902683308599 = true from checked_of_cells (cells := group12_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch92 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group12_seed0, group12_seed1, group12_seed2, group12_seed3, group12_seed4, group12_seed5, group12_seed6, group12_seed7, group12_seed8, group12_seed9, group12_seed10, group12_seed11, group12_seed12, group12_seed13, group12_seed14, group12_seed15, group12_seed16, group12_seed17, group12_seed18, group12_seed19, group12_seed20, group12_seed21, group12_seed22, group12_seed23, group12_seed24, group12_seed25, group12_seed26, group12_seed27, group12_seed28, group12_seed29, group12_seed30, group12_seed31, group12_seed32, group12_seed33, group12_seed34, group12_seed35, group12_seed36, group12_seed37, group12_seed38, group12_seed39, group12_seed40, group12_seed41, group12_seed42, group12_seed43, group12_seed44, group12_seed45, group12_seed46, group12_seed47, group12_seed48, group12_seed49, group12_seed50, group12_seed51, group12_seed52, group12_seed53, group12_seed54, group12_seed55, group12_seed56, group12_seed57, group12_seed58, group12_seed59, group12_seed60, group12_seed61, group12_seed62, group12_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
