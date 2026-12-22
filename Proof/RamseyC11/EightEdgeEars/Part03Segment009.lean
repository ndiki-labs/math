module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment008


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group17_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1981, some w59, some w107, some w614, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w426, none, some w705, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, none, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w158, some w111, some w2537, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w165, none, none, none, none,
  none, some w87, some w21, some w1447, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w7925,
  some w35, none, none, none, none, none, none, none, none, none, some w10287, some w37,
  none, none, none, none, none, none, none, none, none, some w10313, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w1786, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group17_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434910103345, 517983327265, 591152960545, 654820256305,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 0, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373884259, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36945810999, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41377162104, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559303049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1450744353, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group17_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998063639, group17_pathWords0, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords0.checked 18038998063639 = true from checked_of_cells (cells := group17_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w426, none, some w10479, none, none, none, none, none, some w4, some w211, some w5343,
  none, some w1913, none, none, none, none, none, none, some w1454, none, none, some w7024,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, some w18257, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, none, some w2993, none, none, none, none,
  none, some w146, none, none, none, some w189, none, none, none, none, none, none,
  none, none, none, some w1487, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w12482, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, some w472, none, none, none, some w642,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group17_pathWords1 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 591129704020, 0, 728117618020, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591129704005, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 728117617990, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 26888210225, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1416051233, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group17_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998065815, group17_pathWords1, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group17_pathWords1.checked 18038998065815 = true from checked_of_cells (cells := group17_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w426, none, some w705, none, none, none, none, none, some w4, some w1244, some w5343,
  none, some w7514, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w599, some w340, some w14, none, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1463, some w111, none, none, none, none, some w445, none, none,
  none, none, some w73, none, none, none, none, some w4184, none, none, none, none,
  none, none, none, none, none, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w2140,
  some w12482, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9971, some w2736, none, none, none,
  none, some w2115, none, none, none, none, some w4308, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group17_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591129704005, 0, 728117618245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124385, 18916942625, 23211909921, 0, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 45507559955, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 0, 45507356244, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1164392993, 1416051233, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1182308899, 1450744355,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  1450744356, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group17_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998067735, group17_pathWords2, 2, [0, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group17_pathWords2.checked 18038998067735 = true from checked_of_cells (cells := group17_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w994, none, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, none, none, none, none, none, none, none, some w66, some w6555, some w5343,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, some w11312, none, some w526,
  some w80, some w1275, none, none, some w183, some w359, some w15, some w1725, none, none, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w10230, some w10285, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w2140,
  some w12482, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724
]
private def group17_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 434923674145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981943365, 591129704005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 26901781025, 0, 36344969761,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 27182729634, 0,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606213, 41373890117, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1164392993, 1416051233, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372
]⟩

private def group17_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998069799, group17_pathWords3, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group17_pathWords3.checked 18038998069799 = true from checked_of_cells (cells := group17_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w994, none, some w107, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, some w6208,
  none, none, none, none, none, none, none, none, some w5, some w4857, some w4421, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w448, none, some w526,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1725, none, some w246, some w85, some w204,
  none, none, none, some w158, some w111, some w2537, none, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2296, some w928, none, none, none, none, none,
  none, some w87, some w21, some w6139, some w13100, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24829
]
private def group17_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 434923674145, 0, 591152960545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 654734664790, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793175585, 0, 36344969761,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182729634, 0,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  0, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 40920916549, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587107704
]⟩

private def group17_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998090295, group17_pathWords4, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group17_pathWords4.checked 18038998090295 = true from checked_of_cells (cells := group17_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w845, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w1527, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w15645, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w15644, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w1902,
  some w4813, none, none, none, some w436, some w5797, some w15, some w5530, none, some w3670, some w1091, some w88,
  none, none, none, some w12783, some w111, some w11314, none, some w13026, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w11450, some w18936, some w11624, none, none, none, none,
  none, some w400, some w86, some w18718, some w3676, some w739, none, none, none, none, none, none,
  some w479, some w28039, some w10272, some w3416, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407, some w12615, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11160
]
private def group17_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591132058900, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591132038230, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36947060033,
  41376245057, 0, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 0,
  36947059986, 41397146642, 45507564562, 0, 0, 0, 18546727459, 23211909651, 27136662051,
  0, 36945614451, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36947059988, 41376245012, 45507354964, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36945752389, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940566, 36945752406, 40923439446, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494, 2557682006, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585876088
]⟩

private def group17_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998090319, group17_pathWords5, 3, [2, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group17_pathWords5.checked 18038998090319 = true from checked_of_cells (cells := group17_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, none, some w228, some w50, none, none, none, some w25,
  none, some w8021, none, none, some w227, some w56, none, none, none, none, some w27, some w13317,
  none, some w13388, some w8721, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w13387, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w15046, some w1572, some w9315,
  some w8577, some w1037, none, none, some w10112, some w51, some w15, some w6456, some w1270, some w7377, some w124, some w88,
  none, none, none, some w18087, some w111, some w18263, some w8518, some w18720, some w123, some w176, none, none,
  none, none, some w563, some w82, some w352, some w9290, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w958, none, none, none, none, none, none, none, none,
  some w159, some w90, some w18873, some w5597, none, none, none, none, none, none, none, some w10237,
  some w113, none, none, none, none, none, none, none, none, none, some w11518, some w114,
  none, none, none, none, none, none, none, none, none, some w11576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, none, some w312,
  none, none, none, none, none, none, none, none, none, some w1385
]
private def group17_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690748435, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 434390009620,
  0, 591147656980, 654820156180, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147647350, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27793171777, 32373941569, 36946728561,
  40926259761, 45507564081, 0, 0, 15729103954, 18630613554, 23211909906, 27180632482, 32373937234,
  36946671186, 40926265650, 45507564562, 0, 0, 0, 18566711059, 23211909651, 27156645651,
  32373888019, 36945880851, 40926265635, 45507564051, 0, 0, 0, 0, 23211909652,
  27793175060, 32373936724, 36344865556, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946712421, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40920916566, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946727959, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391833464, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43794044809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171
]⟩

private def group17_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959311, group17_pathWords6, 3, [1, 2, 5]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group17_pathWords6.checked 18038997959311 = true from checked_of_cells (cells := group17_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, some w614, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, some w109,
  none, some w7471, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w9227, none, some w1375,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w7377, some w1694, none,
  none, none, none, some w18087, some w111, some w18263, none, some w18720, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w2296, some w11513, some w8637, none, none, none, none,
  none, some w146, some w21, some w958, some w13100, some w1241, none, none, none, none, none, none,
  some w159, some w23, some w18873, some w5597, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12454, some w23523,
  none, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12463, none, none, none, some w1223,
  none, none, none, none, none, none, none, none, none, some w2661
]
private def group17_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146738980, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27181881457, 0, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946671186, 41390925122, 0, 0, 0, 0, 18566711059, 23211909651, 27156645651,
  0, 36945880851, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36945622612, 41390925092, 45507228244, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946712421, 40920916549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40920916566, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 975459953, 1160419441, 0, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1118406419, 0,
  0, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165652
]⟩

private def group17_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959319, group17_pathWords7, 3, [0, 2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group17_pathWords7.checked 18038997959319 = true from checked_of_cells (cells := group17_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, some w730, some w845, none, some w473, some w228, some w50, none, none, none, some w25,
  some w1589, some w1527, none, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w31615, some w8719, some w3741, none, none, none, none, none, some w31, none, some w9461,
  none, none, none, none, none, none, none, none, some w34, some w15644, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w1902,
  some w4813, none, none, none, none, some w1540, some w15, some w6456, none, some w913, some w1091, some w88,
  none, none, none, some w5518, some w111, some w3655, none, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w15221, some w6491, some w15496, none, none, none, none,
  none, some w675, some w86, some w11448, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24435, some w10034, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group17_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591132038740, 654775031380, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 591132057925, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591132038230, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36947060033,
  41376245057, 0, 0, 0, 0, 17556871730, 23211909906, 27180632482, 0,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 17556871715, 23211909651, 27180632483,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36945753620, 40922912340, 45507352148, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36947059013, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309109526, 2557714966, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group17_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998091279, group17_pathWords8, 3, [2, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group17_pathWords8.checked 18038998091279 = true from checked_of_cells (cells := group17_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  some w72, some w9466, some w13405, some w705, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, some w4857, some w4421, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w9227, none, some w1375,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, some w1694, none,
  none, none, none, some w158, some w111, some w2537, none, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w1239, some w6187, none, none, none, none,
  none, some w87, some w21, some w6139, some w6155, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w7272, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17576, some w14708, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group17_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591152621140, 654734665300, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 654734664790, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27181881457, 0, 36344965681,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41390925122, 0, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  0, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40922850900, 45507225172, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 41390924357, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2309191201, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309189924, 2586932772, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group17_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998092311, group17_pathWords9, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group17_pathWords9.checked 18038998092311 = true from checked_of_cells (cells := group17_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, some w31625, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, some w13495, none, none, none, none, some w77, none,
  some w72, some w9466, some w13405, some w705, none, none, none, none, none, some w66, none, some w11716,
  none, some w154, none, none, none, none, none, none, some w74, some w11713, some w3567, some w2406,
  none, none, none, none, none, none, none, some w9463, none, none, none, none,
  none, none, none, none, none, none, some w13430, none, none, none, none, none,
  none, none, none, none, none, some w13460, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w7320, none, some w1286,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1725, some w1387, none, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, some w13098, none, none, none,
  none, none, some w264, some w168, some w582, some w11443, some w1239, some w1196, none, none, none, none,
  none, some w308, some w169, some w11440, some w1182, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w5835,
  some w10294, none, none, none, none, none, none, none, none, none, some w6496, some w13186,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w250, some w5501, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14660, some w3380, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group17_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 591135064945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 728115602755, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591152621140, 654734665300, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 591135183685, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 591129949270, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591149752855, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662303023480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701243725705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27182930033, 0, 36946859553,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 40920835395, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36945948980, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945621829, 40926057285, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41393938967, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43827732856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2271560481, 2587121185, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309101364, 2557878580, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group17_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998092327, group17_pathWords10, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group17_pathWords10.checked 18038998092327 = true from checked_of_cells (cells := group17_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1981, some w59, some w107, some w614, some w1046, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  some w265, some w15643, some w7004, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w4857, some w4421, some w91,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w9227, none, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, some w4802, some w1695,
  none, none, none, some w158, some w111, some w2537, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w3844, some w4002, some w165, none, none, none, none,
  none, some w87, some w21, some w6139, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w7925,
  some w4614, none, none, none, none, none, none, none, none, none, some w10287, some w6175,
  none, none, none, none, none, none, none, none, none, some w10313, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w6059, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17576, some w1442, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group17_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434910103345, 517983327265, 591152960545, 654820256305,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591129949780, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 654734664790, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27181881457, 0, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 40920900930, 45507372354, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373884259, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36945810999, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41377162104, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559303049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2268484641, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309189924, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group17_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998094359, group17_pathWords11, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group17_pathWords11.checked 18038998094359 = true from checked_of_cells (cells := group17_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  some w265, some w15643, some w7004, some w3204, none, none, none, none, none, some w66, none, some w10432,
  none, none, none, none, none, none, none, none, some w74, some w11713, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3821, some w14, some w7320, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1725, none, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, some w1374, some w10231, some w4002, some w10365, none, none, none, none,
  none, some w308, some w169, some w11440, some w11501, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w250, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14660, some w11161, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group17_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129949780, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  444690731845, 0, 591129961285, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129949270, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18093742625, 23211909921, 27182930033, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945622580, 40920823380, 45507229268, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945621829, 41374147397, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2271560481, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309101364, 2585884212, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group17_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998094375, group17_pathWords12, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords12.checked 18038998094375 = true from checked_of_cells (cells := group17_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, none, some w1125, some w614, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, none, none, none, none, some w25,
  some w744, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, some w211, some w3310,
  some w31888, some w9507, none, none, none, none, none, none, some w5, none, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w9227, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, none, some w1241, none, none, none, none, none, none,
  none, none, none, some w5596, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, some w149, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23862, none, none, none, some w7835, none, none,
  none, none, none, none, none, none, none, some w12736
]
private def group17_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 362514326035, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 654734664805, 728115651685, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27181881457, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 1737073441, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1729339973, 0, 0, 0, 2844201541, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201542
]⟩

private def group17_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997967383, group17_pathWords13, 2, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group17_pathWords13.checked 18038997967383 = true from checked_of_cells (cells := group17_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w2996, none, some w11717, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w2698, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w18724,
  some w1299, none, none, none, some w436, some w51, some w15, some w4145, none, some w3670, some w1091, some w88,
  none, none, none, some w158, some w111, some w10137, none, some w28058, some w13124, some w93, none, none,
  none, none, some w563, some w82, some w895, some w28059, some w6502, some w11624, none, none, none, none,
  none, some w400, some w86, some w4166, some w3676, some w739, none, none, none, none, none, none,
  some w479, some w13042, some w10272, some w3416, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407, some w12615, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11160
]
private def group17_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 0,
  591136183315, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36946011457,
  41391973697, 0, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 0,
  36947059986, 41397146642, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27131549811,
  0, 36946011411, 41380369427, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36946011412, 41391973652, 45507354964, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36947042629, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940566, 36947042646, 40923439446, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494, 2557682006, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585876088
]⟩

private def group17_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998123087, group17_pathWords14, 3, [2, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group17_pathWords14.checked 18038998123087 = true from checked_of_cells (cells := group17_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1443, some w14, some w1688, some w281, some w1575,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1322, some w1585, some w162, some w365, none, none, none, none,
  none, some w752, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w862, some w23, some w181, some w1195, none, none, none, none, none, none, none, some w1053,
  some w35, none, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group17_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373871444, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 40922850390, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group17_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998123287, group17_pathWords15, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group17_pathWords15.checked 18038998123287 = true from checked_of_cells (cells := group17_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1981, some w59, some w107, some w614, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, none, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w158, some w111, some w2537, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w1143, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w1786, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group17_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434910103345, 517983327265, 591152960545, 654820256305,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 0, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373884259, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36945606228, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1450744353, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group17_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998127127, group17_pathWords16, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords16.checked 18038998127127 = true from checked_of_cells (cells := group17_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, none, none, none, none, none, none, none, some w66, some w1405, some w1176,
  none, some w8759, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, some w14994, none, some w13039,
  some w80, some w1275, none, none, some w183, some w359, some w15, some w1550, none, some w1199, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, none, some w407, some w343, none, none, none, none, none,
  none, some w308, some w169, some w2677, some w2545, some w1100, none, none, none, none, none, none,
  some w1847, some w174, some w1175, some w7995, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  some w1786, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, some w11132, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group17_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591146415685, 0, 728116573285, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 26904987425, 0, 36946863905,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946736709, 41390601797, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 40921805910, 45507285830, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 1450744353, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 2309125716, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group17_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998000167, group17_pathWords17, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords17.checked 18038998000167 = true from checked_of_cells (cells := group17_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w19692, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w109,
  none, some w4032, none, some w1113, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w4201, none, some w19981,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, none, some w209, none, some w2251, none, none,
  none, some w19318, none, none, none, some w51, none, some w692, none, none, none, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, none, none, some w2175, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w19317, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, none, some w2110,
  none, some w149, none, none, none, some w1944, none, none, none, some w3375, none, some w312,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w17761,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17760
]
private def group17_pathWords18 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 591149884705, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 591146407540, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591146407030, 0, 728118792790, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 0, 18630613537, 0, 27186993697, 0, 0,
  0, 45507433009, 0, 0, 0, 18630613554, 0, 27186993714, 0,
  0, 0, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 0, 0, 45507564084, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507424854, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844214049, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2735887988, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735887478
]⟩

private def group17_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998188711, group17_pathWords18, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords18.checked 18038998188711 = true from checked_of_cells (cells := group17_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w30145, some w4835, some w15521, some w11660, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  some w6536, some w322, none, none, none, none, none, none, none, none, some w77, some w490,
  some w5071, some w7000, none, none, none, none, none, none, none, some w30525, some w1405, some w967,
  none, none, none, none, none, none, none, none, some w4852, some w6999, none, none,
  none, none, none, none, none, none, none, some w31581, none, none, none, none,
  none, none, none, none, none, none, some w32002, none, none, none, none, none,
  none, none, none, none, none, some w32347, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9308, none, none, none, none, none, none,
  none, some w752, some w169, some w4161, none, none, none, none, none, none, none, none,
  some w1847, some w7922, none, none, none, none, none, none, none, none, none, some w7923,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14509, some w1841, some w1788, some w6856, none, none,
  none, none, none, none, none, some w5486, some w9128, some w2111, none, none, none, none,
  none, none, none, none, some w12553, some w12584, none, none, none, none, none, none,
  none, none, none, some w14658
]
private def group17_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 229318892065, 289213553185, 357664594465, 434672015905, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 370567389715, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943140, 591129695860, 0, 0, 0, 0, 0, 0, 0,
  431520096565, 517981942885, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 591129695350, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982110840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109123465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945605988, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945605733, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605959, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1395300468, 1737073204, 2023366964, 2309100372, 0, 0, 0, 0, 0,
  0, 0, 1737073205, 2023366965, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367494, 2309100358, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100359
]⟩

private def group17_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120290087, group17_pathWords19, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords19.checked 17764120290087 = true from checked_of_cells (cells := group17_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w883, some w3177, some w3, none, some w84, none, some w19680, some w7484, some w208, none, none,
  none, some w2, none, some w83, none, some w13391, none, some w207, none, none, none, some w25,
  none, some w322, none, some w31596, none, none, none, none, none, none, some w11648, none,
  some w265, some w311, some w7004, some w3204, none, none, none, none, none, some w10393, none, some w1059,
  none, none, none, none, none, none, none, none, none, some w3001, none, none,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, none, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w2251, none, some w15163,
  some w1646, some w8641, none, none, some w8470, some w51, some w203, some w692, none, none, some w1621, some w3692,
  none, none, none, some w158, some w1120, some w1789, none, none, some w28665, none, none, none,
  none, none, some w14970, some w14991, some w1374, some w1143, some w4002, some w10365, none, none, none, none,
  none, some w14992, some w11379, some w4164, some w7948, some w30022, none, none, none, none, none, none,
  none, some w18711, some w9355, none, none, none, none, none, none, none, none, some w7924,
  some w7400, none, none, none, none, none, none, none, none, none, some w9348, some w7962,
  none, none, none, none, none, none, none, none, none, some w9371, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, none, none, some w4751, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14624, some w6069, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17716
]
private def group17_pathWords20 : PathTable 10 := ⟨#[
  0, 182946387505, 233345423905, 298089816865, 0, 434991899425, 0, 591131989105, 654786837025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591151843090,
  0, 728118944530, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591129953635, 0, 0, 0, 0, 0, 0, 370192062580, 0,
  517981943380, 591147398740, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  425514862405, 0, 591129700165, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591147398230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 27186993697, 0, 36311546401,
  40924177185, 45507434033, 0, 0, 14584088994, 18630613554, 22675038994, 27186993714, 0,
  0, 40924177170, 45507434034, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 41374139747, 0, 0, 0, 0, 0, 23138572404,
  26594678900, 32373880404, 36945606228, 40920823380, 45507229268, 0, 0, 0, 0,
  0, 26619774789, 32373871461, 36946712389, 41373886277, 45507224421, 0, 0, 0,
  0, 0, 0, 0, 36945622102, 41391584342, 0, 0, 0,
  0, 0, 0, 0, 0, 36945749319, 41373885767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376175224, 43506881656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43543512969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 0, 0,
  2269471521, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2266117716, 2585867860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587251832
]⟩

private def group17_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998225415, group17_pathWords20, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords20.checked 18038998225415 = true from checked_of_cells (cells := group17_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w84, none, some w107, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w3435, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w448, none, some w526,
  some w80, some w41, none, none, some w17, some w51, some w203, some w692, none, some w246, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1522, some w1226, none, none, none, none, none,
  none, some w87, some w21, some w5833, some w896, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9981, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7783, none, some w631, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group17_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591152960545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591129703510, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 27793175585, 0, 36344969761,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606469, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450457633, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073221, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group17_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998319671, group17_pathWords21, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords21.checked 18038998319671 = true from checked_of_cells (cells := group17_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w107, some w614, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w426, none, some w705, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w3435, none, some w91,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w2251, none, some w1375,
  some w418, some w41, none, none, some w17, some w51, some w203, some w692, none, some w246, none, none,
  none, none, none, some w158, some w1120, some w1789, none, some w18721, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w3679, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17303, some w149, none, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7783, none, some w631, none, none, none, none,
  none, none, none, none, none, some w17577
]
private def group17_pathWords22 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591129703510, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 27186993697, 0, 36344965681,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 0, 0, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36945941619, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41390597957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417189921, 1737073441, 0,
  2309190689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073221, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309190694
]⟩

private def group17_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998321687, group17_pathWords22, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords22.checked 18038998321687 = true from checked_of_cells (cells := group17_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w740, some w3, some w823, some w84, some w431, some w31685, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, some w741, none, none, none, none, some w77, none,
  some w72, some w426, none, some w705, none, none, none, none, none, some w66, none, some w252,
  none, some w154, none, none, none, none, none, none, some w74, some w3435, none, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w202, some w2251, none, some w1286,
  some w80, some w4831, none, none, some w3142, some w51, some w203, some w692, some w1387, some w28125, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, some w2290, some w18721, some w2895, some w5300, none, none,
  none, none, some w264, some w168, some w582, some w266, some w1239, some w1196, none, none, none, none,
  none, some w308, some w169, some w7375, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, some w8579, some w8640, none, none, none, none, none, none, none, some w5835,
  some w2024, none, none, none, none, none, none, none, none, none, some w6496, some w1769,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9981, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, some w24285, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group17_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 251665864225, 298089816865, 361760323105, 434991899425, 517983196705, 591152829985, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 591146411845, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 22675039009, 27186993697, 0, 36946859553,
  40926266145, 45507434017, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 32373949794,
  36947051874, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  32373892419, 36945941619, 40924176915, 45507434019, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945949509, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373889622, 45507424550, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450457633, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2271351621, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group17_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998321703, group17_pathWords23, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group17_pathWords23.checked 18038998321703 = true from checked_of_cells (cells := group17_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w883, some w1, some w3, some w915, some w84, some w59, some w107, some w7484, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w426, none, none, none, none, none, none, none, some w4, none, some w1059,
  none, some w18, none, none, none, none, none, none, some w5, some w3435, none, some w91,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, none, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w3389, none, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w692, some w254, some w246, some w1621, some w3692,
  none, none, none, some w158, some w1120, some w1789, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w1143, some w1226, some w165, none, none, none, none,
  none, some w87, some w21, some w5833, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1923, none, none, none, none, none, none, none, some w7925,
  some w7400, none, none, none, none, none, none, none, none, none, some w10287, some w7962,
  none, none, none, none, none, none, none, none, none, some w10313, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17301, some w149, none, some w4751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7783, none, some w2429, none, none, none, none,
  none, none, none, none, none, some w24437
]
private def group17_pathWords24 : PathTable 10 := ⟨#[
  0, 182946387505, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591152960545, 654786837025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591129700165, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591129703510, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 26752873505, 0, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36947060034, 40924177170, 45507434034, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  32373884259, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36945606228, 41373890132, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606469, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36945810999, 41373885767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41377162104, 43506881656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559303049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417034273, 1737073441, 0,
  2269471521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073221, 0, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309113654
]⟩

private def group17_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998323735, group17_pathWords24, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group17_pathWords24.checked 18038998323735 = true from checked_of_cells (cells := group17_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1125, some w614, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, some w25,
  none, some w322, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w3001, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w2251, none, some w1375,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, some w1694, none,
  none, none, none, some w158, some w1120, some w1789, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2296, some w928, none, none, none, none, none,
  none, some w87, some w21, some w4164, some w13100, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group17_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398230, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 27186993697, 0, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 41390925122, 0, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712389, 40920916549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group17_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998221335, group17_pathWords25, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords25.checked 18038998221335 = true from checked_of_cells (cells := group17_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w1606, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w414, some w274, some w14, some w302, some w281, some w526,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w1322, none, some w162, some w1626, none, none, none, none,
  none, some w752, some w21, none, none, none, none, none, none, none, none, none,
  some w862, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17220, some w4305,
  none, none, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7252, none, none, none, none,
  none, some w8465, none, none, none, none, none, none, none, none, none, some w3819
]
private def group17_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 435815068705, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36344969761,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373871444, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 897096225, 1165531681, 0, 0, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165531683, 0,
  0, 0, 0, 0, 2844218403, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844218148
]⟩

private def group17_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998450999, group17_pathWords26, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords26.checked 18038998450999 = true from checked_of_cells (cells := group17_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, some w614, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w25,
  none, some w3078, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w3197, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1690, some w1375,
  some w79, some w41, none, none, some w436, some w273, some w15, some w303, some w1413, none, some w15304, some w1132,
  none, none, none, some w1052, some w111, some w1121, some w11380, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w895, some w11410, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  none, none, none, none, some w193, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w14854,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14760
]
private def group17_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690744595, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820063780, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373941329, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124626, 18648507154, 23211909906, 27238441746, 32373937474,
  0, 40926253986, 45507563826, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32373884179, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373940564, 36344773156, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 0, 0, 0,
  0, 2557891617, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2844217636, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736871305
]⟩

private def group17_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998450775, group17_pathWords27, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group17_pathWords27.checked 18038998450775 = true from checked_of_cells (cells := group17_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, none, none, none, none,
  some w26, some w2, none, some w477, none, none, some w228, some w50, none, none, none, some w25,
  none, some w4635, none, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, some w273, none, none, none, none, some w124, some w142,
  none, none, none, some w1052, none, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, some w684, some w8642, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11043, some w2242, none, none,
  none, none, some w1615, some w7838, none, none, none, some w7252, none, none, none, none,
  some w611, some w5794, none, none, none, none, none, none, none, none, some w14693, some w12743,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24943
]
private def group17_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 0, 0, 0,
  0, 40926265650, 45507564306, 0, 0, 0, 18648506899, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 40926261780, 45507490324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 895977890, 1165531698, 0, 0,
  0, 0, 2557891346, 2844218130, 0, 0, 0, 1165531683, 0,
  0, 0, 0, 2557891603, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 2557817364, 2844218132, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719176585
]⟩

private def group17_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998450959, group17_pathWords28, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords28.checked 18038998450959 = true from checked_of_cells (cells := group17_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w213, some w274, some w14, some w302, some w1644, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, none, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, some w176, none, none,
  none, none, some w1599, some w168, some w352, none, some w1554, some w6970, none, none, none, none,
  none, some w146, some w169, none, none, none, none, none, none, none, none, none,
  some w159, some w174, some w2762, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w7760, none, some w4305,
  none, none, none, none, none, some w1119, none, none, none, some w2242, none, none,
  none, none, none, some w9191, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17961
]
private def group17_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729124641, 18648507169, 23211909921, 27238441761, 32373949729, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27238441746, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23498203444,
  27793170740, 32373936724, 0, 40926257460, 45507486004, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 41373877622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 628660785, 0, 1165531681, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 1165531698, 0, 0,
  0, 0, 0, 2844218418, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844217908
]⟩

private def group17_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998450855, group17_pathWords29, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords29.checked 18038998450855 = true from checked_of_cells (cells := group17_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w10377, some w704, some w8670, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w265, some w7469, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w3821, some w1282, some w9228, some w27387, some w28048,
  some w80, some w973, none, none, some w183, some w14906, some w4329, some w11310, none, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, some w176, none, none,
  none, none, some w1599, some w168, some w15119, some w28049, some w1554, some w6970, none, none, none, none,
  none, some w308, some w169, some w8549, none, some w897, none, none, none, none, none, none,
  some w10189, some w174, some w2762, some w15503, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  some w1786, some w9110, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w1841, none, none, none, none,
  none, none, none, none, none, some w12510
]
private def group17_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289465211425, 361691126305, 426367293985, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517981943380, 591129700180, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18093742625, 23211909681, 27238441521, 32373888049, 36945884721,
  40926266145, 45507494689, 0, 0, 14049315234, 18091575714, 22605695394, 26647955874, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23498203444,
  27793170740, 32373888564, 36945884724, 40926257460, 45507486004, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606261, 0, 45507555621, 0, 0, 0,
  0, 0, 0, 32373888054, 36945605718, 41373877622, 45507486006, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 1450744353, 1702402593, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1663735925
]⟩

private def group17_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120548007, group17_pathWords30, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group17_pathWords30.checked 17764120548007 = true from checked_of_cells (cells := group17_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w30506, some w431, some w19691, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w72, some w5080, none, some w19987, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, some w1245, none, some w19984,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w14893, some w274, some w14, some w302, none, some w1286,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, some w1387, some w28097, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, some w2290, some w28051, none, some w15504, none, none,
  none, none, some w1599, some w168, some w582, some w266, some w28594, some w1196, none, none, none, none,
  none, some w308, some w169, some w6483, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, some w28590, some w19323, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  none, some w149, none, none, none, some w25747, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11174
]
private def group17_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 423751013425, 517983196705, 591149757985, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517982987860, 591146411860, 0, 728120041780, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728119914790, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729120801, 18648507169, 23211909921, 27238441761, 0, 36946859553,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27238441746, 32373949794,
  36946859874, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32373892419, 36945950019, 0, 45507502611, 0, 0, 0, 0, 23498203444,
  27793170740, 32373941844, 36946650708, 40925274420, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650741, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40925147430, 45507494694, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 0, 1737073441, 0,
  0, 0, 2844218913, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719171958
]⟩

private def group17_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998452775, group17_pathWords31, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 49
  validPaths := (show group17_pathWords31.checked 18038998452775 = true from checked_of_cells (cells := group17_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w1798, some w137, some w2033, none, none, none, none, none, none,
  some w26, some w1797, some w136, some w2032, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w782,
  some w5072, some w31650, none, none, none, none, none, none, none, some w31, some w833, some w6563,
  none, none, none, none, none, none, none, none, some w4200, some w906, none, none,
  none, none, none, none, none, none, none, some w5900, none, none, none, none,
  none, none, none, none, none, none, some w5907, none, none, none, none, none,
  none, none, none, none, none, some w5914, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1582, some w82, some w895, some w11445, none, none, none, none, none, none,
  none, some w400, some w86, some w2339, none, none, none, none, none, none, none, none,
  some w1420, some w9314, none, none, none, none, none, none, none, none, none, some w1552,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12506, some w1569, some w1685, some w6858, none, none,
  none, none, none, none, none, some w5212, some w6851, some w1686, none, none, none, none,
  none, none, none, none, some w12554, some w11134, none, none, none, none, none, none,
  none, none, none, some w24448
]
private def group17_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 302116348705, 362514326305, 430965367585, 0, 0, 0,
  0, 0, 0, 251665994770, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  517983049060, 591147390820, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386485, 0, 0, 0, 0, 0, 0,
  0, 0, 517983049030, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265161080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637927305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207764,
  27793175060, 32373940564, 36946711908, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946711653, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637972, 1737073428, 2023371284, 2309169492, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 2023371285, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371078, 2309169478, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169495
]⟩

private def group17_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559505487, group17_pathWords32, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords32.checked 17901559505487 = true from checked_of_cells (cells := group17_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w8000, some w4835, some w15521, some w30519, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w5316,
  some w744, some w5607, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w5071, some w31582, none, none, none, none, none, none, none, some w66, some w1405, some w8704,
  none, none, none, none, none, none, none, none, some w4852, some w1245, none, none,
  none, none, none, none, none, none, none, some w8053, none, none, none, none,
  none, none, none, none, none, none, some w8070, none, none, none, none, none,
  none, none, none, none, none, some w8079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1599, some w168, some w1322, some w9308, none, none, none, none, none, none,
  none, some w752, some w169, some w4161, none, none, none, none, none, none, none, none,
  some w1847, some w7922, none, none, none, none, none, none, none, none, none, some w1521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w1841, some w1788, some w6856, none, none,
  none, none, none, none, none, some w5486, some w9128, some w2111, none, none, none, none,
  none, none, none, none, some w12553, some w12584, none, none, none, none, none, none,
  none, none, none, some w24432
]
private def group17_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 225040701985, 289213553185, 357664594465, 430393825825, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 302116348435, 362514326035, 430965367315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517981943140, 591129696100, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129691765, 0, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691735, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982045560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108078985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 32373871444, 36945605988, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945605733, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1737073204, 2023366964, 2309100372, 0, 0, 0, 0, 0,
  0, 0, 1737073205, 2023366965, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367494, 2309100358, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100375
]⟩

private def group17_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120552231, group17_pathWords33, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords33.checked 17764120552231 = true from checked_of_cells (cells := group17_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w30147, some w10377, some w704, some w8670, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w5316,
  some w744, some w5607, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w265, some w7469, none, none, none, none, none, none, none, some w66, some w6555, some w8704,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w31583, none, none, none, none,
  none, none, none, none, none, none, some w32003, none, none, none, none, none,
  none, none, none, none, none, some w32350, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1599, some w168, some w1374, some w1143, none, none, none, none, none, none,
  none, some w308, some w169, some w10230, none, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w1841, some w1788, some w8421, none, none,
  none, none, none, none, none, some w12510, some w4542, some w2111, none, none, none, none,
  none, none, none, none, some w11112, some w12584, none, none, none, none, none, none,
  none, none, none, some w12585
]
private def group17_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 233093765665, 289465211425, 361691126305, 426367293985, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 302116348435, 362514326035, 430965367315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517981943380, 591129700180, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981943365, 591129691765, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129699415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982168440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110045065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 32373880404, 36945606228, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606213, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1737073204, 2023366964, 2309109332, 0, 0, 0, 0, 0,
  0, 0, 1663735925, 2023367493, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 2023366966, 2309100358, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309108823
]⟩

private def group17_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120556071, group17_pathWords34, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords34.checked 17764120556071 = true from checked_of_cells (cells := group17_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, none, some w228, some w50, none, none, none, some w25,
  none, some w1527, none, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, some w311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, none, some w913, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, none, some w881, some w123, some w93, none, none,
  none, none, some w1582, some w82, some w895, some w2296, some w928, none, none, none, none, none,
  none, some w400, some w86, some w958, none, none, none, none, none, none, none, none,
  some w479, some w90, some w3166, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9091, some w6382, none, some w312,
  none, none, none, none, none, none, none, some w14477, none, some w1385, none, none,
  none, none, none, none, none, none, none, some w5211
]
private def group17_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 32373940564, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391572342, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069970, 1098422834, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 1098422819, 0,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172
]⟩

private def group17_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998483535, group17_pathWords35, 3, [1, 2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group17_pathWords35.checked 18038998483535 = true from checked_of_cells (cells := group17_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w426, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, some w1052, some w111, some w1121, none, some w2149, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w1388, some w1226, some w2993, none, none, none, none,
  none, some w146, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, some w17578, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w17579, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group17_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36945811059, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36947060004, 41373890132, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  2309190945, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309190948, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group17_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998581911, group17_pathWords36, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group17_pathWords36.checked 18038998581911 = true from checked_of_cells (cells := group17_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w426, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w213, some w274, some w14, some w302, some w1644, some w1586,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, none, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, some w176, none, none,
  none, none, some w1599, some w168, some w352, some w9309, some w1554, some w6970, none, none, none, none,
  none, some w146, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w159, some w174, some w2762, some w1003, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w7760, none, some w2140,
  none, none, none, none, none, some w1119, none, none, none, some w2242, none, none,
  none, none, none, some w9191, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17961
]
private def group17_pathWords37 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591129704020, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729124641, 18648507169, 23211909921, 27238441761, 32373949729, 36947060001,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27238441746, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23498203444,
  27793170740, 32373936724, 36945880884, 40926257460, 45507486004, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 41373877622, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 628660785, 0, 1164392993, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 1165531698, 0, 0,
  0, 0, 0, 2844218418, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844217908
]⟩

private def group17_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998581927, group17_pathWords37, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group17_pathWords37.checked 18038998581927 = true from checked_of_cells (cells := group17_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w426, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w414, some w274, some w14, some w302, some w281, some w2212,
  some w418, some w141, none, none, some w17, some w273, some w15, some w303, none, some w246, none, some w142,
  none, none, none, some w1052, some w111, some w1121, none, some w2149, some w16, some w333, none, none,
  none, none, some w432, some w22, some w1322, some w1522, some w162, some w1626, none, none, none, none,
  none, some w752, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w862, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group17_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591129704020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36947055649,
  41397146657, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36945811059, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373871444, 36945753684, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group17_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998582039, group17_pathWords38, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group17_pathWords38.checked 18038998582039 = true from checked_of_cells (cells := group17_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, some w614, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, some w155,
  none, some w311, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w414, some w274, none, some w302, none, some w1375,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1052, none, some w1121, none, some w28044, none, none, none, none,
  none, none, none, some w22, none, some w2296, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12454, some w4305,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12463, none, some w1385, none, some w1223,
  none, none, none, none, none, none, none, some w472, none, some w14661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658
]
private def group17_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729120289, 18648507169, 0, 27238441761, 0, 36344965681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18648506899, 0, 27238441491,
  0, 36945811219, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36945622612, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 975459953, 1165531681, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1118406419, 0,
  1737073171, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309101396, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646
]⟩

private def group17_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998483479, group17_pathWords39, 2, [0, 2, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords39.checked 18038998483479 = true from checked_of_cells (cells := group17_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells40 : List (Option (WordWitness 10)) := [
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
  none, none, some w1599, some w168, none, some w407, some w343, none, none, none, none, none,
  none, some w308, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w11132, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776
]
private def group17_pathWords40 : PathTable 10 := ⟨#[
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
  27793170740, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2309125716, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246
]⟩

private def group17_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998516263, group17_pathWords40, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords40.checked 18038998516263 = true from checked_of_cells (cells := group17_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, some w614, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w426, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w3435, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, none, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w203, some w303, none, some w246, none, none,
  none, none, none, some w1052, some w1120, some w1121, none, some w2149, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1522, some w1226, none, none, none, none, none,
  none, some w87, some w21, some w5833, some w896, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, some w6063, none, none,
  none, none, none, none, none, some w7783, none, some w631, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group17_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591129703510, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 0, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 18648506899, 22675038739, 27238441491,
  0, 36945811059, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606469, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 2309191252, 0, 0, 0, 0, 0,
  0, 0, 1737073221, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group17_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998843927, group17_pathWords41, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group17_pathWords41.checked 18038998843927 = true from checked_of_cells (cells := group17_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, none, none, none, none,
  some w26, some w2, none, some w477, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w4635, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w490,
  some w11686, none, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w15682, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w2252, some w5549, none,
  some w2504, some w141, none, none, none, some w51, some w15, some w1618, some w851, some w913, some w11526, some w142,
  none, none, none, some w158, some w111, some w2287, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w11356, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w862, some w90, some w15337, some w15372, none, none, none, none, none, none, none, some w1053,
  some w13087, some w11608, none, none, none, none, none, none, none, none, some w1129, some w114,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, some w1385, none, none,
  none, none, none, none, none, none, none, some w5211
]
private def group17_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  508201441300, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662017677430, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793175873, 32373880129, 0,
  40926263841, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180702258, 32373953554,
  36344959906, 41395058706, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31763109908, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 41394903158, 43542386806, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40821732711, 45501003111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172
]⟩

private def group17_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000023823, group17_pathWords42, 3, [2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group17_pathWords42.checked 18039000023823 = true from checked_of_cells (cells := group17_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w401, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w7846, some w15, some w1618, some w8505, some w913, some w124, some w88,
  none, none, none, some w10118, some w111, some w2287, some w12905, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w1109, some w2449, some w1009, none, none, none, none,
  none, some w400, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w6837, none, none,
  none, none, none, none, none, none, none, some w3950
]
private def group17_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 0, 662265427540, 0, 0, 0, 0, 0, 0,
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
  27793175060, 32373940564, 36946712148, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1164411186, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171
]⟩

private def group17_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000024655, group17_pathWords43, 3, [1, 2, 3]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group17_pathWords43.checked 18039000024655 = true from checked_of_cells (cells := group17_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, none, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w744, none, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, some w598, none, none, none, none, none, none, some w31, some w5334, none,
  some w5910, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, some w1618, some w10167, some w913, some w124, some w88,
  none, none, none, some w1463, some w111, some w2287, some w10166, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, some w8550, some w8580, some w6173, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w23667, none,
  none, none, none, none, none, none, none, none, some w12483
]
private def group17_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983049285, 0, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27180702258, 31744105010,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 27180702243,
  31744104995, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712133, 41374217797, 43790136901, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1416069426, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416069411
]⟩

private def group17_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000032783, group17_pathWords44, 3, [1, 2, 4]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group17_pathWords44.checked 18039000032783 = true from checked_of_cells (cells := group17_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w1527, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w311, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w5797, some w15, some w1618, some w8505, some w913, some w124, some w88,
  none, none, none, some w12783, some w111, some w2287, some w12905, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w2296, some w928, some w1009, none, none, none, none,
  none, some w400, some w86, some w958, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w7807
]
private def group17_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18546727474, 23211909906, 27180702258, 31760882226,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18546727459, 23211909651, 27180702243,
  31760882211, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36945622612, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585884244
]⟩

private def group17_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000056399, group17_pathWords45, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group17_pathWords45.checked 18039000056399 = true from checked_of_cells (cells := group17_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w845, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w1589, some w1527, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w311, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w7846, some w15, some w1618, some w9252, some w913, some w124, some w88,
  none, none, none, some w10118, some w111, some w2287, some w4781, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, some w928, some w1009, none, none, none, none,
  none, some w675, some w86, some w958, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w6072
]
private def group17_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18624322098, 23211909906, 27180702258, 31763564962,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18624322083, 23211909651, 27180702243,
  31763564963, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586973780
]⟩

private def group17_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000057359, group17_pathWords46, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords46.checked 18039000057359 = true from checked_of_cells (cells := group17_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, some w845, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w744, some w1527, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, some w598, none, none, none, none, none, none, some w31, some w833, some w3310,
  some w5910, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, some w1618, some w10167, some w913, some w124, some w88,
  none, none, none, some w1463, some w111, some w2287, some w10166, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w928, some w1009, none, none, none, none,
  none, some w675, some w86, some w13028, some w6501, some w6173, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12483, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24763
]
private def group17_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434890119730, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 434890119715, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147398725, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27180702258, 31744105010,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 27180702243,
  31744104995, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945622597, 41391584837, 43790136901, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416069411,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585884229
]⟩

private def group17_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000064527, group17_pathWords47, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords47.checked 18039000064527 = true from checked_of_cells (cells := group17_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells48 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  none, some w25019, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25202
]
private def group17_pathWords48 : PathTable 10 := ⟨#[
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
  1737073171, 0, 0, 0, 2723575827, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2742555222
]⟩

private def group17_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000154767, group17_pathWords48, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group17_pathWords48.checked 18039000154767 = true from checked_of_cells (cells := group17_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells49 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  none, some w17742, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12718
]
private def group17_pathWords49 : PathTable 10 := ⟨#[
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
  1737073171, 0, 0, 0, 2719512147, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843812694
]⟩

private def group17_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000154895, group17_pathWords49, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group17_pathWords49.checked 18039000154895 = true from checked_of_cells (cells := group17_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, some w730, some w3867, some w1111, some w473, some w228, some w50, none, none, none, some w25,
  some w1589, some w2996, some w1556, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w426, some w8719, some w3741, none, none, none, none, none, some w31, none, some w9461,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w10447, none, none, none, none, none,
  none, none, none, none, none, some w10461, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w1902,
  some w4813, none, none, none, none, some w7846, some w15, some w1618, some w9252, some w913, some w1091, some w88,
  none, none, none, some w10118, some w111, some w2287, some w4781, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w15221, some w6491, some w15496, none, none, none, none,
  none, some w675, some w86, some w11448, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w13140, some w10312,
  none, none, none, none, none, none, none, none, none, some w13189, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24771
]
private def group17_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434885855650, 508217039410, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434885007475, 508217039395,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591129704020, 654775031380, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 591132057925, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662019920920, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696714084745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36947060033,
  41376245057, 0, 0, 0, 0, 18624322098, 23211909906, 27180702258, 31763564962,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 18624322083, 23211909651, 27180702243,
  31763564963, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36945753620, 40922912340, 45507352148, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36947059013, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146648, 43544630296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586015256
]⟩

private def group17_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000155663, group17_pathWords50, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group17_pathWords50.checked 18039000155663 = true from checked_of_cells (cells := group17_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells51 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23709, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24766
]
private def group17_pathWords51 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1447526691,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585888581
]⟩

private def group17_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000293903, group17_pathWords51, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group17_pathWords51.checked 18039000293903 = true from checked_of_cells (cells := group17_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, some w13298, some w83, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w15532, some w322, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, some w598, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w3001, some w8729, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, none,
  none, none, none, none, none, some w51, some w203, some w1618, some w9252, some w913, some w124, some w88,
  none, none, none, some w158, some w1120, some w2287, some w4781, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w928, some w1009, none, none, none, none,
  none, some w675, some w86, some w4164, some w10292, none, none, none, none, none, none, none,
  some w725, some w90, some w9355, some w11572, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group17_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371314956850, 434991899410, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371314956835, 434991899155, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147398230, 662265427030, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 22675038994, 27180702258, 31763564962,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 22675038739, 27180702243,
  31763564963, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712389, 41391589189, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391584342, 43790136406, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group17_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000318479, group17_pathWords52, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group17_pathWords52.checked 18039000318479 = true from checked_of_cells (cells := group17_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells53 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, some w9091, none, none, none,
  none, none, some w398, some w2488, none, none, none, none, none, none, none, none,
  some w611, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14760
]
private def group17_pathWords53 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 983069970, 0, 0, 0,
  0, 0, 2557891602, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736871305
]⟩

private def group17_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000547919, group17_pathWords53, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords53.checked 18039000547919 = true from checked_of_cells (cells := group17_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w1798, some w137, some w2033, none, none, none, none, none, none,
  some w26, some w1797, some w136, some w2032, some w1111, none, some w228, some w50, none, none, none, some w5316,
  some w744, some w5607, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, some w598, none, none, none, none, none, none, some w31, some w833, some w6563,
  some w5910, none, none, none, none, none, none, none, some w34, some w906, some w32101, none,
  none, none, none, none, none, none, none, some w5900, none, none, none, none,
  none, none, none, none, none, none, some w5907, none, none, none, none, none,
  none, none, none, none, none, some w5914, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, some w11346, some w913, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, some w12897, some w881, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, some w2339, some w8580, some w6173, none, none, none, none, none, none,
  some w1420, some w90, some w28668, some w29216, none, none, none, none, none, none, none, some w1552,
  some w15330, none, none, none, none, none, none, none, none, none, some w1745, some w15390,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group17_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 302116348705, 362514326305, 430965367585, 0, 0, 0,
  0, 0, 0, 251665994770, 302116348690, 362514326290, 430965367570, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 302116348435, 362514326035, 430965367315, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386485, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265427270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265161080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637927305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31475669554,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31475669539, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 41374217797, 43790136901, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41374217542, 43790136646, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572567, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789870456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group17_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000556047, group17_pathWords54, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group17_pathWords54.checked 18039000556047 = true from checked_of_cells (cells := group17_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w989, some w853, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w215, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w448, some w1644, some w526,
  some w80, some w283, none, none, some w17, some w51, some w15, some w1763, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, some w2671, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w11354, none, some w1555, some w2175, none, none, none, none,
  none, some w146, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w159, some w23, some w11509, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w7833, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group17_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444690810145, 508219136545, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 661982312020, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27793175585, 32373949729, 36344969761,
  40926266145, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  31763638659, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31762061364, 0, 41398265124, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41378134134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2843952417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group17_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315191, group17_pathWords55, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group17_pathWords55.checked 18039006315191 = true from checked_of_cells (cells := group17_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w100, some w853, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, none, some w215, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1318, some w14, some w448, some w281, some w526,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1871, none, some w85, some w142,
  none, none, none, some w158, some w111, some w2597, some w2671, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w9251, none, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w862, some w23, some w11507, some w192, none, none, none, none, none, none, none, some w1053,
  some w170, some w619, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group17_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444690813985, 508219136545, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 0, 661982312020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630588961, 23211909921, 27793175585, 32373953569, 36344969761,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31763696034,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31763638659, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31762979364, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41377151094, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group17_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315319, group17_pathWords56, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group17_pathWords56.checked 18039006315319 = true from checked_of_cells (cells := group17_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w989, some w431, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w72, none, some w215, some w1113, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1501, some w14, some w1761, some w1644, some w1286,
  some w80, some w8634, none, none, some w183, some w51, some w15, some w1763, some w1387, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, some w2290, none, none, some w176, none, none,
  none, none, some w264, some w168, some w11354, some w266, some w1554, some w1196, none, none, none, none,
  none, some w146, some w169, none, some w1182, some w2128, none, none, none, none, none, none,
  some w8522, some w174, some w11509, none, none, none, none, none, none, none, none, some w9318,
  some w167, some w19284, none, none, none, none, none, none, none, none, some w9358, some w161,
  none, none, none, none, none, none, none, none, none, some w9386, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w14686, some w7833, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14746
]
private def group17_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 444690810145, 517983196705, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  517982987860, 0, 661982312020, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18162939425, 23211909921, 27182799393, 32373949729, 36946859553,
  40926266145, 45503239713, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  32373892419, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 31762061364, 36946650708, 40926257460, 45507551540, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373949734, 36945605718, 41378134134, 0, 0, 0,
  0, 0, 0, 0, 0, 36946858599, 41373877607, 45503238759, 0,
  0, 0, 0, 0, 0, 0, 0, 41393923704, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827488649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2553566753, 2843952417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2724545417
]⟩

private def group17_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006317223, group17_pathWords57, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group17_pathWords57.checked 18039006317223 = true from checked_of_cells (cells := group17_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w72, none, some w215, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1318, some w14, some w2747, some w281, some w1375,
  some w2504, some w141, none, none, some w17, some w51, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w158, some w111, some w2597, some w2671, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, some w1577, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w11507, some w192, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w14839,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group17_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517982987860, 0, 661982312020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630588961, 23211909921, 27181881393, 32373953569, 36344965681,
  40926263841, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31763638659, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41377151094, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2843956772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group17_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006317335, group17_pathWords58, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group17_pathWords58.checked 18039006317335 = true from checked_of_cells (cells := group17_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, none, some w215, some w4041, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1501, some w14, some w1761, some w2751, some w1286,
  some w80, some w141, none, none, some w183, some w51, some w15, none, some w1387, none, some w85, some w142,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w7893, some w266, some w5566, some w1196, none, none, none, none,
  none, some w752, some w169, none, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w14512, none, none, none, none, some w11228, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11069, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group17_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 0, 661982312020, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18162939425, 23211909921, 27182799393, 32373954081, 36946859553,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 0, 32373949794,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373892404, 36946650708, 40926057300, 45507551540, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1412986401, 0, 0,
  0, 0, 2843956769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445632052, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group17_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006317351, group17_pathWords59, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group17_pathWords59.checked 18039006317351 = true from checked_of_cells (cells := group17_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w265, none, some w215, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w2747, some w1673, some w188,
  some w1727, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w267, none,
  none, none, none, some w158, some w111, none, some w2674, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1143, some w1555, some w165, none, none, none, none,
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
  none, some w8439
]
private def group17_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517981943380, 0, 661982312020, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27181881393, 32373957921, 36946990113,
  41398265121, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884259, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36945606228, 41398265124, 45507555620, 0, 0, 0, 0,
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
  0, 2722456457
]⟩

private def group17_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006319255, group17_pathWords60, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group17_pathWords60.checked 18039006319255 = true from checked_of_cells (cells := group17_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w989, some w853, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w265, none, some w215, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w1761, some w1644, some w526,
  some w80, some w1037, none, none, some w183, some w51, some w15, some w1763, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, none, none, some w176, none, none,
  none, none, some w264, some w168, some w15119, some w1143, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, none, some w1160, some w897, none, none, none, none, none, none,
  some w10189, some w174, some w11509, none, none, none, none, none, none, none, none, some w11442,
  some w167, some w1184, none, none, none, none, none, none, none, none, some w11508, some w161,
  none, none, none, none, none, none, none, none, none, some w11561, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w5781, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411, some w14745,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group17_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 444690810145, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  517981943380, 0, 661982312020, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27182799393, 32373949729, 36344969761,
  40926266145, 45507564081, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32373888564, 36945606228, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 41373894501, 45507555621, 0, 0, 0,
  0, 0, 0, 32373888054, 36945605718, 41378134134, 0, 0, 0,
  0, 0, 0, 0, 0, 36945871719, 41373877607, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41378133624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43574847369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557884961, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124, 2723575860, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group17_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006319271, group17_pathWords61, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group17_pathWords61.checked 18039006319271 = true from checked_of_cells (cells := group17_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w100, some w59, none, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w265, none, some w215, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1318, some w14, some w2747, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, some w267, some w142,
  none, none, none, some w158, some w111, some w2597, some w2674, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w9251, some w1143, some w162, some w165, none, none, none, none,
  none, some w752, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w11381, some w23, some w11507, some w192, none, none, none, none, none, none, none, some w13031,
  some w170, some w619, none, none, none, none, none, none, none, none, some w13123, some w37,
  none, none, none, none, none, none, none, none, none, some w13165, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8439
]
private def group17_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 444690813985, 517983327265, 0, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517981943380, 0, 661982312020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630588961, 23211909921, 27181881393, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 41398265154, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  32373884259, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31762979364, 36945606228, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373884214, 36946650198, 41377151094, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36945810279, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377150584, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559118729, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2722456457
]⟩

private def group17_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006319383, group17_pathWords62, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group17_pathWords62.checked 18039006319383 = true from checked_of_cells (cells := group17_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w9420, some w3182, some w853, some w2697, some w13420, some w13, none, none,
  none, some w30211, none, some w11665, none, none, none, some w12, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w30395, none,
  none, some w9460, some w215, some w2622, none, none, none, none, none, some w30643, none, some w31618,
  none, some w19962, none, none, none, none, none, none, some w30809, none, some w8725, some w789,
  none, none, none, none, none, none, none, some w81, none, some w53, none, none,
  none, none, none, none, none, none, some w11746, none, none, none, none, none,
  none, none, none, none, none, some w11757, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1282, some w1761, none, some w28043,
  some w80, some w41, none, none, some w183, none, some w26459, none, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2671, none, some w16, some w92, none, none,
  none, none, some w264, some w26793, none, some w2296, some w3999, some w5873, none, none, none, none,
  none, some w308, some w27046, some w10232, some w11503, some w1241, none, none, none, none, none, none,
  some w336, some w174, some w1200, some w192, none, none, none, none, none, none, none, some w385,
  some w170, some w619, none, none, none, none, none, none, none, none, some w455, some w11560,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6049, none, none, some w193, some w10057, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25007
]
private def group17_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390555185, 434918561905, 508219136545, 591131858545, 662034610225,
  728121033505, 0, 0, 0, 298082077090, 0, 434917312930, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371266722340, 0,
  0, 591131670100, 661982312020, 728049481300, 0, 0, 0, 0, 0,
  442709418565, 0, 591132825445, 0, 728051619685, 0, 0, 0, 0,
  0, 0, 486280930390, 0, 661986489430, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662034608440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696949085065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909681, 27182799393, 0, 36945811057,
  40926266145, 45507564577, 0, 0, 14049315234, 0, 23204170146, 0, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  31763638659, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909684,
  27669338660, 0, 36945622612, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27793171269, 30392558149, 36945729381, 41374155589, 45507228229, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920884310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43559317816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073201, 0,
  0, 2557891617, 2721338993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722305929
]⟩

private def group17_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764128440887, group17_pathWords63, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords63.checked 17764128440887 = true from checked_of_cells (cells := group17_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch65 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w611, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group18_pathWords0 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group18_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006348815, group18_pathWords0, 3, [2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group18_pathWords0.checked 18039006348815 = true from checked_of_cells (cells := group18_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, some w1363, some w1125, some w38, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w4213, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  some w72, some w311, some w9486, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, some w11778, none, none, none, none, none, none, some w5, none, some w3442, some w789,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w11746, none, none, none, none, none,
  none, none, none, none, none, some w11757, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w1375,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, none, some w5840, none,
  none, none, none, some w158, some w111, none, some w2671, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w11614, none, none, none, none,
  none, some w87, some w21, some w958, some w5572, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w11560,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11167, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17754
]
private def group18_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 508218218545, 591147587185, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728048821570, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591147398740, 662371903060, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 728048820805, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662371902550, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662034608440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696949085065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36344965681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40854054210, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  31763638659, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45503051300, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 41398243909, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43559317816,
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
  0, 2724664201
]⟩

private def group18_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006349847, group18_pathWords1, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group18_pathWords1.checked 18039006349847 = true from checked_of_cells (cells := group18_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w3182, some w431, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, some w13495, none, none, none, none, some w77, none,
  some w72, some w311, some w9486, some w2706, none, none, none, none, none, some w66, none, some w11716,
  none, some w154, none, none, none, none, none, none, some w74, none, some w8725, some w2406,
  none, none, none, none, none, none, none, some w9463, none, some w32938, none, none,
  none, none, none, none, none, none, some w9482, none, none, none, none, none,
  none, none, none, none, none, some w9493, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w1761, none, some w1286,
  some w80, some w8634, none, none, some w183, some w51, some w15, none, some w1387, none, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, some w13098, none, none, none,
  none, none, some w264, some w168, some w582, some w11443, some w3409, some w1196, none, none, none, none,
  none, some w308, some w169, some w958, some w1182, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w28476, none, none, none, none, none, none, none, none, none, some w455, some w9369,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w14686, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w9189,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17754
]
private def group18_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434918561905, 517983196705, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 728115602755, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591147398740, 662371903060, 728115652180, 0, 0, 0, 0, 0,
  444690731845, 0, 591135183685, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661986489430, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591149752855, 0, 728051835415, 0, 0,
  0, 0, 0, 0, 0, 0, 661986366520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696177214345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27182799393, 0, 36946859553,
  40926266145, 45503239713, 0, 0, 14049315234, 18630613554, 23211909906, 0, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 40920835395, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36945948980, 40920884820, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712421, 40926057285, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40857068055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43511075896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2553566753, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844201524, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2724664201
]⟩

private def group18_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006349863, group18_pathWords2, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group18_pathWords2.checked 18039006349863 = true from checked_of_cells (cells := group18_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1370, some w59, some w1125, some w38, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  some w265, some w311, some w15681, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, none, some w3442, some w789,
  none, none, none, none, none, none, none, some w3086, none, some w10478, none, none,
  none, none, none, none, none, none, some w11746, none, none, none, none, none,
  none, none, none, none, none, some w11757, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w188,
  some w79, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w4802, none,
  none, none, none, some w158, some w111, none, some w2674, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w3844, some w4002, some w165, none, none, none, none,
  none, some w87, some w21, some w958, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w192, none, none, none, none, none, none, none, some w115,
  some w13091, some w619, none, none, none, none, none, none, none, none, some w140, some w11560,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8439
]
private def group18_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434902833265, 517983327265, 591147587185, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591147398740, 661986489940, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662371902550, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728053924375, 0, 0,
  0, 0, 0, 0, 0, 0, 662034608440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696949085065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36946990113,
  40926265905, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40920900930, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884259, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40859157015, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43559317816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2722456457
]⟩

private def group18_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006351895, group18_pathWords3, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group18_pathWords3.checked 18039006351895 = true from checked_of_cells (cells := group18_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w3182, some w853, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  some w265, some w311, some w15681, some w3204, none, none, none, none, none, some w66, none, some w10432,
  none, none, none, none, none, none, none, none, some w74, none, some w8725, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w9482, none, none, none, none, none,
  none, none, none, none, none, some w9493, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w1761, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, none, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, some w1374, some w10231, some w4002, some w10365, none, none, none, none,
  none, some w308, some w169, some w958, some w11501, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w9369,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14624, some w11161, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17687
]
private def group18_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434918561905, 508219136545, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591147398740, 661986489940, 728115590740, 0, 0, 0, 0, 0,
  444690731845, 0, 591129961285, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661986489430, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661986366520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696177214345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27182799393, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 0, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945622580, 40920823380, 45507229268, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712421, 41374147397, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43511075896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2266117716, 2585884212, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585884216
]⟩

private def group18_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006351911, group18_pathWords4, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group18_pathWords4.checked 18039006351911 = true from checked_of_cells (cells := group18_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w797, some w853, some w721, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w215, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w448, none, some w526,
  some w80, some w283, none, none, some w17, some w51, some w15, some w1550, some w1871, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, some w277, some w2671, some w2150, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w284, some w1160, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5848, some w37,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8425, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group18_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 434926880545, 508219136545, 591149754145, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27793175585, 0, 36344969761,
  40926266145, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 31763696034,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  31763638659, 36946011459, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41373894501, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2553443924, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group18_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006380599, group18_pathWords5, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords5.checked 18039006380599 = true from checked_of_cells (cells := group18_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w215, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w2747, some w11353, some w1375,
  some w1727, some w283, none, none, some w17, some w51, some w15, none, none, none, some w267, none,
  none, none, none, some w158, some w111, some w277, some w2671, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w407, some w1555, some w1951, none, none, none, none,
  none, some w146, some w21, some w284, some w1160, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14718, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group18_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27181881393, 31762061361, 36344965681,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  31763638659, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946736724, 41398265124, 45503116884, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41373894501, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2737137545
]⟩

private def group18_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006380695, group18_pathWords6, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group18_pathWords6.checked 18039006380695 = true from checked_of_cells (cells := group18_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, some w853, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, some w97, some w215, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w1761, some w1644, some w526,
  some w80, some w1037, none, none, some w183, some w51, some w15, some w1763, some w1871, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, some w2150, none, some w176, none, none,
  none, none, some w264, some w168, some w11354, some w407, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w284, some w1160, some w1100, none, none, none, none, none, none,
  some w159, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w200,
  some w167, some w1184, none, none, none, none, none, none, none, none, some w5848, some w161,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w10040, some w7833, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25148
]
private def group18_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 508219136545, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 591146415700, 661982312020, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27182799393, 32373949729, 36344969761,
  40926266145, 45507564081, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 31763696034,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 36946011459, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 31762061364, 36946736724, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36946650981, 41373894501, 45507285829, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891121, 2843952417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739218313
]⟩

private def group18_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006380711, group18_pathWords7, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group18_pathWords7.checked 18039006380711 = true from checked_of_cells (cells := group18_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, some w97, some w215, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1443, some w14, some w1688, some w281, some w1575,
  some w2504, some w141, none, none, some w17, some w51, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w158, some w111, some w2597, some w2671, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w9251, some w1585, some w162, some w365, none, none, none, none,
  none, some w752, some w21, some w284, some w1160, some w2127, none, none, none, none, none, none,
  some w862, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w1053,
  some w170, some w619, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w14852,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17756
]
private def group18_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 591146415700, 661982312020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  40926263841, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31763638659, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31762979364, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36946650981, 41373894501, 45503031141, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41398248534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2844205908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2725663625
]⟩

private def group18_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006380823, group18_pathWords8, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group18_pathWords8.checked 18039006380823 = true from checked_of_cells (cells := group18_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, some w853, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w97, some w215, some w814, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1443, some w14, some w1688, some w10169, some w1575,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1550, some w1871, some w1199, some w85, some w142,
  none, none, none, some w158, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9311, some w1766, some w8638, none, none, none, none,
  none, some w752, some w169, some w284, some w1160, some w1100, none, none, none, none, none, none,
  some w862, some w174, some w1175, some w1195, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w5848, some w161,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24779, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17756
]
private def group18_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 508219136545, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18583488289, 23211909921, 27173422881, 31762979361, 36946929441,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 31763696034,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36946011444, 40853730900, 45507285844, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36946650981, 41373894501, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586273076, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2725663625
]⟩

private def group18_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006380839, group18_pathWords9, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords9.checked 18039006380839 = true from checked_of_cells (cells := group18_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w215, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w1375,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, none, some w267, none,
  none, none, none, some w158, some w111, some w277, some w2671, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w7959, some w2220, none, none, none, none,
  none, some w87, some w21, some w284, some w1577, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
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
private def group18_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36344965681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  31763638659, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41398249044, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41398264389, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group18_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006382615, group18_pathWords10, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group18_pathWords10.checked 18039006382615 = true from checked_of_cells (cells := group18_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w797, some w431, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w97, some w215, some w814, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w1761, none, some w1286,
  some w80, some w8634, none, none, some w183, some w51, some w15, some w1550, some w1387, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, some w2150, none, some w15494, none, none,
  none, none, some w264, some w168, some w582, some w266, some w7959, some w1196, none, none, none, none,
  none, some w308, some w169, some w284, some w1182, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w5838,
  some w167, some w13246, none, none, none, none, none, none, none, none, some w5848, some w161,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w14686, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14746
]
private def group18_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434926880545, 517983196705, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27182799393, 0, 36946859553,
  40926266145, 45503239713, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 32373949794,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 36946011459, 0, 45507306819, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36946650708, 41398249044, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 40926057285, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41373877607, 45503239719, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2553566753, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2724545417
]⟩

private def group18_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006382631, group18_pathWords11, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords11.checked 18039006382631 = true from checked_of_cells (cells := group18_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w182, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w97, some w215, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w188,
  some w79, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w267, none,
  none, none, none, some w158, some w111, some w277, some w2674, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w1143, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w1355,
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
  none, some w8439
]
private def group18_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434906896945, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591146415700, 661982312020, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36946990113,
  40926265905, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  32373884259, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36945606228, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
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
  0, 2722456457
]⟩

private def group18_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006384663, group18_pathWords12, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group18_pathWords12.checked 18039006384663 = true from checked_of_cells (cells := group18_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w797, some w853, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w97, some w215, some w790, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w1761, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1550, some w1871, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1403, some w9410, none, none, none, none,
  none, some w308, some w169, some w9310, some w1160, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w5848, some w161,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14663, some w6069, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group18_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434926880545, 508219136545, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591146415700, 661982312020, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27182799393, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 31763696034,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 40921806420, 45507294804, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946010949, 41373894501, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309125684, 2585867860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group18_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006384679, group18_pathWords13, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group18_pathWords13.checked 18039006384679 = true from checked_of_cells (cells := group18_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, some w853, some w721, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w311, some w8057, some w2622, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w19681, some w8725, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w9482, none, none, none, none, none,
  none, none, none, none, none, some w9493, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w1761, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1550, some w1871, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w2150, some w4812, none, none, none,
  none, none, some w264, some w168, none, some w7899, some w3999, some w5873, none, none, none, none,
  none, some w308, some w169, some w18723, some w11503, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w5848, some w9369,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group18_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 508219136545, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 653810300500, 728049481300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591135847510, 661986489430, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661986366520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696177214345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27182799393, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 31763696034,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 35335009876, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945990469, 41374155589, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43511075896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group18_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006413351, group18_pathWords14, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords14.checked 18039006413351 = true from checked_of_cells (cells := group18_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, some w1363, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w426, some w215, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w6109, some w11353, some w1586,
  some w1482, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w158, some w111, some w2537, some w2671, some w2149, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1555, some w6186, none, none, none, none,
  none, some w146, some w21, some w1218, some w1160, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w6944, some w37,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w6395, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, none, some w3136, none, none, none, none,
  none, none, none, none, none, some w7832
]
private def group18_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 508218218545, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27156645681, 31762061361, 36947060001,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  31763638659, 36945811059, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 41398265124, 45503440164, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36945606501, 41373894501, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985227313,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 0, 2843939414, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944295
]⟩

private def group18_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006446231, group18_pathWords15, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords15.checked 18039006446231 = true from checked_of_cells (cells := group18_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, some w853, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, some w426, some w215, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w1761, some w1644, some w1586,
  some w80, some w7996, none, none, some w183, some w51, some w15, some w1763, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, none, none, some w176, none, none,
  none, none, some w264, some w168, some w11354, some w9309, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w1218, some w1160, none, none, none, none, none, none, none,
  some w159, some w174, some w11509, some w1003, none, none, none, none, none, none, none, some w200,
  some w167, some w1184, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w24710, some w7833, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411, some w14745,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25018
]
private def group18_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 591129704020, 661982312020, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27182799393, 32373949729, 36947060001,
  40926266145, 45507364129, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 31762061364, 36945880884, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36945606501, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 41378134134, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557691169, 2843952417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124, 2723575860, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2723574665
]⟩

private def group18_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006446247, group18_pathWords16, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group18_pathWords16.checked 18039006446247 = true from checked_of_cells (cells := group18_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1363, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, some w426, some w215, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1318, some w14, some w5248, some w281, some w1375,
  some w1482, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, some w267, some w142,
  none, none, none, some w158, some w111, some w2597, some w2671, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w9251, some w1522, some w162, some w365, none, none, none, none,
  none, some w752, some w21, some w1218, some w1160, some w189, none, none, none, none, none, none,
  some w862, some w23, some w181, some w192, none, none, none, none, none, none, none, some w1053,
  some w170, some w619, none, none, none, none, none, none, none, none, some w6944, some w37,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25010
]
private def group18_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218218545, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 591129704020, 661982312020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630588961, 23211909921, 27170216481, 32373953569, 36344965681,
  40860275745, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31763638659, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31762979364, 36945753684, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36945606501, 41373894501, 45507351109, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722445193
]⟩

private def group18_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006446359, group18_pathWords17, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group18_pathWords17.checked 18039006446359 = true from checked_of_cells (cells := group18_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1981, some w1363, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w426, some w215, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w1375,
  some w1482, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w158, some w111, some w2537, some w2671, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w2220, none, none, none, none,
  none, some w87, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w6944, some w37,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6414, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group18_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434910103345, 508218218545, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591129704020, 661982312020, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36344965681,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  31763638659, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2735892361
]⟩

private def group18_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006448151, group18_pathWords18, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group18_pathWords18.checked 18039006448151 = true from checked_of_cells (cells := group18_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w426, some w215, some w705, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w1761, none, some w1286,
  some w80, some w8634, none, none, some w183, some w51, some w15, some w1725, some w1387, none, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w582, some w266, some w1239, some w1196, none, none, none, none,
  none, some w308, some w169, some w7375, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w5835,
  some w167, none, none, none, none, none, none, none, none, none, some w6496, some w161,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w14512, none, none, none, none, some w25695, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11069, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w17755
]
private def group18_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591129704020, 661982312020, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27182799393, 0, 36946859553,
  40926266145, 45503239713, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945949509, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1412986401, 0, 0,
  0, 0, 2843964961, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445632052, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2724692805
]⟩

private def group18_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006448167, group18_pathWords19, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords19.checked 18039006448167 = true from checked_of_cells (cells := group18_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1981, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w426, some w215, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w188,
  some w1483, some w1404, none, none, some w17, some w51, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, some w158, some w111, some w2537, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w1143, some w1226, some w165, none, none, none, none,
  none, some w87, some w21, some w1218, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w7925,
  some w170, some w619, none, none, none, none, none, none, none, none, some w6944, some w37,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w6059, some w2528, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8421, some w1442, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17694
]
private def group18_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434910103345, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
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
  27793174820, 32373880404, 36945606228, 41373890132, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36945810999, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2268484641, 2553697313, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309109332, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072632
]⟩

private def group18_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006450199, group18_pathWords20, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group18_pathWords20.checked 18039006450199 = true from checked_of_cells (cells := group18_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, some w1363, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, some w745, none, some w4213, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w8057, some w2622, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4857, some w3442, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w11746, none, none, none, none, none,
  none, none, none, none, none, some w11757, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w1375,
  some w1482, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w5840, some w2221,
  none, none, none, some w158, some w111, some w2537, some w2671, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w7899, some w3999, some w5873, none, none, none, none,
  none, some w87, some w21, some w6139, some w5572, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w6944, some w11560,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w11194, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group18_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 508218218545, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728048821570, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 653810300500, 728049481300, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 662371902550, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662034608440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696949085065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36344965681,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 40854054210, 45503440194, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  31763638659, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 35335009876, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 41398243909, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43559317816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2742101078, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group18_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006478871, group18_pathWords21, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords21.checked 18039006478871 = true from checked_of_cells (cells := group18_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w853, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w311, some w8057, some w2622, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w11713, some w8725, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w9482, none, none, none, none, none,
  none, none, none, none, none, some w9493, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w1761, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1725, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, none, some w7899, some w3999, some w5873, none, none, none, none,
  none, some w308, some w169, some w11440, some w11503, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w9369,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group18_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 508219136545, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 653810300500, 728049481300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129949270, 661986489430, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661986366520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696177214345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27182799393, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 35335009876, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945621829, 41374155589, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43511075896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group18_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006478887, group18_pathWords22, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords22.checked 18039006478887 = true from checked_of_cells (cells := group18_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w30243, some w3556, some w30663, some w853, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w7000, some w215, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w6999, some w898, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w9198, some w7842, some w209, some w14950, some w1761, some w27093, none,
  some w80, some w1335, none, none, some w183, some w26238, some w26469, some w26819, some w1871, none, some w85, some w1348,
  none, none, none, some w158, some w1120, some w1789, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w10233, some w1587, some w1130, none, none, none, none,
  none, some w752, some w169, some w3282, some w6152, none, none, none, none, none, none, none,
  some w862, some w174, some w7951, some w7964, none, none, none, none, none, none, none, some w7923,
  some w167, none, none, none, none, none, none, none, none, none, some w9347, some w161,
  none, none, none, none, none, none, none, none, none, some w10308, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w6856, some w24767, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6406, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group18_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 306640886305, 371317053985, 443542968865, 508219136545, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129695860, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129695350, 661982311510, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434149169, 14302091809, 18630613537, 22355155489, 27182799393, 31226108449, 0,
  40926266145, 45507433249, 0, 0, 14049315234, 19165055394, 23207315874, 27721435554, 31763696034,
  0, 40926266130, 45507433234, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945745524, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945741669, 41373894469, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41376314454, 43507020886, 0, 0,
  0, 0, 0, 0, 0, 36945605959, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506812809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2309100372, 2586007156, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group18_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764128670503, group18_pathWords23, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords23.checked 17764128670503 = true from checked_of_cells (cells := group18_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4630, some w84, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w215, some w814, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w905, some w898, some w6597,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w202, some w10141, none, some w1375,
  some w79, some w283, none, none, some w17, some w51, some w203, some w692, none, none, some w267, none,
  none, none, none, some w158, some w1120, some w1789, some w2671, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w1692, some w6152, some w9404, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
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
private def group18_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316135985, 434991899425, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 661982311510, 728048497750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 22675039009, 27186969121, 0, 36344965681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  31763638659, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41373894469, 45503031109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group18_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006642711, group18_pathWords24, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group18_pathWords24.checked 18039006642711 = true from checked_of_cells (cells := group18_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3556, some w84, some w853, some w721, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, some w215, some w814, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w905, some w898, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w202, some w10141, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w203, some w692, some w1871, some w1199, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w308, some w169, some w1692, some w6152, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w5848, some w161,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, some w250, some w6409, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group18_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371317053985, 434991899425, 508219136545, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591146415190, 661982311510, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 22675039009, 27186969121, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 22675038994, 27186993714, 31763696034,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650949, 41373894469, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  2271560481, 2557753889, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group18_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006642727, group18_pathWords25, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords25.checked 18039006642727 = true from checked_of_cells (cells := group18_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4630, some w84, some w1363, some w107, some w38, some w750, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, some w215, none, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w3435, some w898, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w202, some w10141, none, some w1375,
  some w1482, some w283, none, none, some w17, some w51, some w203, some w692, none, some w246, some w267, some w2221,
  none, none, none, some w158, some w1120, some w1789, some w2671, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1522, some w1226, some w1130, none, none, none, none,
  none, some w87, some w21, some w5833, some w6152, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w6944, some w37,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group18_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316135985, 434991899425, 508218218545, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591129703510, 661982311510, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 22675039009, 27186969121, 0, 36344965681,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  31763638659, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945753684, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606469, 41373894469, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2735884169
]⟩

private def group18_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006708247, group18_pathWords26, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords26.checked 18039006708247 = true from checked_of_cells (cells := group18_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w1606, some w853, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w215, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w414, some w274, some w14, some w302, some w10163, some w526,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, some w1871, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, some w2671, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w1587, some w1130, none, none, none, none,
  none, some w87, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w96, some w23, some w7950, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3513, none, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w5510
]
private def group18_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 435815068705, 508219136545, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729120289, 18648507169, 23211909921, 27238441761, 31477766689, 36344969761,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 31763696034,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763638659, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41373894486, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023371809,
  0, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944023
]⟩

private def group18_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006839351, group18_pathWords27, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords27.checked 18039006839351 = true from checked_of_cells (cells := group18_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w30221, some w704, some w8019, some w853, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w265, some w7469, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w18089, some w26531, some w1761, some w10163, none,
  some w80, some w973, none, none, some w183, some w26188, some w4329, some w26830, some w1871, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, some w1374, some w1143, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, some w8549, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w7950, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w17298, some w9110, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w1841, none, none, none, none,
  none, none, none, none, none, some w12510
]
private def group18_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298336164385, 361691126305, 443794627105, 508219136545, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517981943380, 591129700180, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18626419233, 23458257441, 27182799393, 31477766689, 0,
  40926266145, 45507494689, 0, 0, 14049315234, 18646010274, 22605695394, 27737164194, 31763696034,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 32373880404, 36945606228, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606261, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373894486, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1412995617, 1702402593, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1663735925
]⟩

private def group18_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764128936487, group18_pathWords28, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group18_pathWords28.checked 17764128936487 = true from checked_of_cells (cells := group18_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, none, some w30667, some w5068, none, some w354, some w50, none, none, none, some w25,
  none, some w30666, some w4197, none, some w3319, some w56, none, none, none, none, some w27, some w782,
  none, none, some w215, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w31847, some w10477,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1121, some w27117, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4582, none, some w4365, some w679, none, none, none, none, none, none, none, none,
  some w28482, some w11615, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, some w5771, none,
  some w611, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, some w3515, some w3966, none, none, none, none,
  none, none, none, none, some w17643, some w25686, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14739
]
private def group18_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 0, 443792198050, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 0, 443792140675, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 653810287990, 728049468790, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27238441491,
  31475280259, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32273208406, 0, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 0, 40863142999, 45503091799, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 1985221283, 0, 2557891603, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 2553418838, 2843939926, 0,
  0, 0, 0, 0, 0, 0, 0, 2553418839, 2843939927,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719242121
]⟩

private def group18_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006839311, group18_pathWords29, 2, [2, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group18_pathWords29.checked 18039006839311 = true from checked_of_cells (cells := group18_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w13329, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w215, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w11347, some w1375,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w303, none, none, some w267, none,
  none, none, none, some w1052, some w111, some w1121, some w2671, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w284, some w1160, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8425, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group18_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793709105, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476848689, 36344965681,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 0, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763638659, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41373894501, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2553443924, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group18_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006904855, group18_pathWords30, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group18_pathWords30.checked 18039006904855 = true from checked_of_cells (cells := group18_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells31 : List (Option (WordWitness 10)) := [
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
  none, some w149, none, none, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17758
]
private def group18_pathWords31 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2725786710
]⟩

private def group18_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006904871, group18_pathWords31, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group18_pathWords31.checked 18039006904871 = true from checked_of_cells (cells := group18_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, some w1363, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w426, some w215, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w11347, some w2212,
  some w1482, some w283, none, none, some w17, some w273, some w15, some w303, none, some w246, some w267, some w2221,
  none, none, none, some w1052, some w111, some w1121, some w2671, some w2149, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1522, some w1226, some w1130, none, none, none, none,
  none, some w87, some w21, some w1218, some w1160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w6944, some w37,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w6395, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w5510
]
private def group18_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 508218218545, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476848689, 36947055649,
  40860275745, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763638659, 36945811059, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36945753684, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 41373894501, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985227313,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944023
]⟩

private def group18_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006970391, group18_pathWords32, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords32.checked 18039006970391 = true from checked_of_cells (cells := group18_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4630, some w84, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w215, none, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w1560, some w898, some w8089,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w11347, some w1375,
  some w2343, some w283, none, none, some w17, some w273, some w203, some w303, none, none, some w267, none,
  none, none, none, some w1052, some w1120, some w1121, some w2671, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w1587, some w1130, none, none, none, none,
  none, some w87, some w21, some w1066, some w6152, some w5874, none, none, none, none, none, none,
  some w96, some w23, some w7951, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group18_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316135985, 434991899425, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 661982311510, 728048486230, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 31476848689, 36344965681,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  0, 41398265154, 0, 0, 0, 0, 18648506899, 22675038739, 27238441491,
  31763638659, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41373894469, 45503104869, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41376314454, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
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

private def group18_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039007101463, group18_pathWords33, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group18_pathWords33.checked 18039007101463 = true from checked_of_cells (cells := group18_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3556, some w84, some w853, none, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w215, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w8705, some w898, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w202, some w302, some w10163, some w526,
  some w80, some w973, none, none, some w183, some w273, some w203, some w303, some w1871, none, some w85, some w993,
  none, none, none, some w1052, some w1120, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, some w3282, some w6152, none, none, none, none, none, none, none,
  some w336, some w174, some w7951, some w7964, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1703, none, none, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group18_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371317053985, 434991899425, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691990, 661982311510, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 22675039009, 27238441761, 31477766689, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 22675038994, 27238441746, 31763696034,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 22675038739, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373894469, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376314454, 43507020886, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1699185441, 0,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group18_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039007101479, group18_pathWords34, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group18_pathWords34.checked 18039007101479 = true from checked_of_cells (cells := group18_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, some w730, none, some w1111, none, some w354, some w50, none, none, none, some w25,
  some w1589, none, some w1556, none, some w3319, some w56, none, none, none, none, some w27, none,
  some w401, none, some w598, none, none, none, none, none, none, some w31, none, none,
  some w9483, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w7846, some w15, some w1618, some w18430, some w913, some w124, some w771,
  none, none, none, some w10118, some w111, some w2287, some w4781, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w9262, some w1109, some w9349, some w8632, none, none, none, none,
  none, some w4775, some w86, none, some w7960, some w9372, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23992, none,
  some w611, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12603, some w6431, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group18_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508217039410, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 508217039395,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662021038405, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 18624322098, 23211909906, 27180702258, 31763563426,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18624322083, 23211909651, 27180702243,
  31763564963, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 32273208916, 36946712148, 41376314900, 45503092308, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 0, 41398264133, 43545747781, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1981323811, 0, 2557891603, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553946471, 2843943271,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group18_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039008413199, group18_pathWords35, 3, [2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group18_pathWords35.checked 18039008413199 = true from checked_of_cells (cells := group18_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, none, some w845, some w1111, none, some w354, some w50, none, none, none, some w25,
  none, some w1527, some w1556, none, some w3319, some w56, none, none, none, none, some w27, none,
  none, some w311, some w8057, some w2622, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w13419, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w51, some w15, some w1618, some w18430, some w913, some w124, some w771,
  none, none, none, some w158, some w111, some w2287, some w4781, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, none, some w7899, some w3999, some w5873, none, none, none, none,
  none, some w4775, some w86, some w958, some w18937, some w10358, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, some w5771, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, some w3515, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group18_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217039410, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 508217039395,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 653810300500, 728049481300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662021018710, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 18630613554, 23211909906, 27180702258, 31763563426,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  31763564963, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 0, 35335009876, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 36946712421, 41376313669, 45503092581, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 1985221283, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 2553418838, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group18_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039008444943, group18_pathWords36, 3, [2, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group18_pathWords36.checked 18039008444943 = true from checked_of_cells (cells := group18_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, some w730, none, some w5068, none, some w354, some w50, none, none, none, some w25,
  some w1589, none, some w4197, none, some w3319, some w56, none, none, none, none, some w27, none,
  some w401, none, some w215, none, none, none, none, none, none, some w31, none, none,
  some w9483, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w1540, some w15, some w6901, none, some w913, some w124, some w771,
  none, none, none, some w5518, some w111, some w4773, none, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w9262, some w1109, some w9349, some w8632, none, none, none, none,
  none, some w4775, some w86, none, some w7960, some w9372, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12460, some w2736, none, none, none,
  some w611, none, none, none, none, none, some w5485, none, none, none, some w17718, none,
  none, none, none, none, none, none, none, none, some w11147
]
private def group18_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662021038405, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 17556871730, 23211909906, 27180370338, 0,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 17556871715, 23211909651, 27180312963,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 32273208916, 36946712148, 41376314900, 45503092308, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 0, 41398264133, 43545747781, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1097304483, 1450744355,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 0, 2587391508, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2553946437
]⟩

private def group18_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006316047, group18_pathWords37, 3, [2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group18_pathWords37.checked 18039006316047 = true from checked_of_cells (cells := group18_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, some w627, some w2697, some w485, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, some w19954, none, none, none, none, some w77, none,
  none, some w311, some w31844, some w2134, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w15684, some w2406,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w2668, none, some w526,
  some w80, some w2764, none, none, some w183, some w51, some w15, none, some w1619, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w18849, none, none, none,
  none, none, some w264, some w168, none, some w2296, some w928, some w3549, none, none, none, none,
  none, some w308, some w169, some w958, some w18942, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w7979,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w2163, some w10057, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11146, some w5509, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group18_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 508219267105, 591131858545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 728032044355, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 653542913620, 728033752660, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 662103471190, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27182929953, 0, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630613554, 23211909906, 0, 31763704194,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40837276995, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945622612, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712421, 41381466949, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43827753256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891633, 2721338993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2552312918, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group18_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002153511, group18_pathWords38, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group18_pathWords38.checked 18039002153511 = true from checked_of_cells (cells := group18_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w11672, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w62, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w7512,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w302, some w10164, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, some w1619, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w3068, none, none, none,
  none, none, some w1599, some w168, none, none, some w584, some w326, none, none, none, none,
  none, some w308, some w169, none, some w282, none, none, none, none, none, none, none,
  some w336, some w174, some w2025, some w1356, none, none, none, none, none, none, none, some w1521,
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
private def group18_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 443794757665, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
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
  27793170740, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41390606166, 45501985878, 0, 0,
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

private def group18_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002645031, group18_pathWords39, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group18_pathWords39.checked 18039002645031 = true from checked_of_cells (cells := group18_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells40 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, some w23412, some w9974,
  none, none, some w3130, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, some w17422, none,
  none, none, none, none, none, none, none, none, some w1788
]
private def group18_pathWords40 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 893950497, 1215714081, 0, 0, 1985231393,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 1985251747, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964
]⟩

private def group18_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014703911, group18_pathWords40, 3, [0, 2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords40.checked 18039014703911 = true from checked_of_cells (cells := group18_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1301, some w84, some w132, none, some w110, some w13, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w12, none, none, none, some w25,
  some w6538, some w322, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w967,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2439, none, some w2440, some w245, some w2670, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9218, some w1373, some w10168, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w1847, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11042, none,
  some w2325, some w17347, some w8400, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7254, some w23815, some w17401, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, some w4542, none, none, none, none, none,
  none, none, none, none, some w12553
]
private def group18_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371322364705, 434991899425, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129692005, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14067210785, 0, 23161578273, 27188110113, 31751512865, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23161578003, 27188109843,
  31751512595, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 880319009, 0, 1450722081, 1686741793, 1955177249,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1418306067,
  1686741523, 1955176979, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 2023367493, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367494
]⟩

private def group18_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014973991, group18_pathWords41, 2, [0, 2, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords41.checked 18039014973991 = true from checked_of_cells (cells := group18_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, some w132, none, some w38, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w215, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w4861, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w245, some w10173, some w526,
  some w80, some w283, none, none, some w17, some w51, some w15, some w258, some w708, none, some w85, some w204,
  none, none, none, some w158, some w111, some w1373, some w2020, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1587, some w1130, none, none, none, none,
  none, some w87, some w21, none, some w1160, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6151, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w2325, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, some w17685
]
private def group18_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 661982299495, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27188110113, 31764003361, 36344969761,
  40926266145, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41373894501, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41373893718, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450722081, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585868357
]⟩

private def group18_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039023092279, group18_pathWords42, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group18_pathWords42.checked 18039023092279 = true from checked_of_cells (cells := group18_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells43 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3130, none, some w5501, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24669
]
private def group18_pathWords43 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 1985231393,
  0, 2587121185, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554532455
]⟩

private def group18_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014705703, group18_pathWords43, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords43.checked 18039014705703 = true from checked_of_cells (cells := group18_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w10367, some w11630, some w3, none, none, some w132, none, some w32030, none, none, none,
  some w6534, some w2, none, none, some w131, none, some w32189, some w7022, none, none, none, some w25,
  none, none, some w921, none, some w32017, some w9506, none, none, none, none, some w11649, none,
  none, some w311, some w8057, some w2622, none, none, none, none, none, some w11670, none, none,
  none, none, none, none, none, none, none, none, some w11683, none, some w5909, none,
  none, none, none, none, none, none, none, none, some w4861, none, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, some w25884, some w12776, some w1318, some w14, some w245, some w10173, none,
  some w28805, some w29079, none, none, none, some w51, some w15, some w258, some w708, some w12971, some w9338, some w29360,
  none, none, none, some w158, some w111, some w1373, some w2020, some w12970, some w11475, some w11619, none, none,
  none, none, some w26458, some w15021, none, some w7899, some w3999, some w5873, none, none, none, none,
  none, some w26791, some w12894, some w958, some w7956, some w10358, none, none, none, none, none, none,
  some w27042, none, some w6151, some w9382, none, none, none, none, none, none, none, none,
  some w28682, some w7963, none, none, none, none, none, none, none, none, some w11502, some w5861,
  none, none, none, none, none, none, none, none, none, some w9370, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17422, none,
  some w17649, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24848
]
private def group18_pathWords44 : PathTable 10 := ⟨#[
  0, 153167877745, 217592387185, 298089816865, 0, 0, 508224447265, 0, 662020839025,
  0, 0, 0, 251662788370, 298089816850, 0, 0, 508224447250, 0,
  662369036050, 728069730610, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 661986366595, 728069730595, 0, 0, 0, 0, 371266333060, 0,
  0, 591147398740, 653810300500, 728049481300, 0, 0, 0, 0, 0,
  442703190085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 486181274710, 0, 662265365590, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 661982299495, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333293681, 15728924273, 18630588961, 23211909921, 27188110113, 31764003361, 0,
  41398064753, 43545548401, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  35524121506, 40874963250, 43893745426, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 35524121251, 40874963235, 45504358163, 0, 0, 0, 0, 23204111236,
  27668949380, 0, 35335009876, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27668396101, 30386329669, 36946712421, 41391585349, 45503092581, 0, 0, 0,
  0, 0, 0, 30377477206, 0, 41373893718, 43790074966, 0, 0,
  0, 0, 0, 0, 0, 0, 41376302439, 43507008871, 0,
  0, 0, 0, 0, 0, 0, 0, 41374147912, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43511075977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985251747, 0, 2554685203, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2587379047
]⟩

private def group18_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039023124999, group18_pathWords44, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords44.checked 18039023124999 = true from checked_of_cells (cells := group18_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w3300, some w3, some w30399, some w797, some w132, some w721, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, some w3330, none, none, none, none, some w77, none,
  none, some w97, none, none, none, none, none, none, none, some w66, none, none,
  some w1910, some w8758, none, none, none, none, none, none, some w74, none, some w1513, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w245, none, none,
  some w80, some w4830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w308, none, none, some w2080, some w1100, none, none, none, none, none, none,
  none, none, some w1175, some w1875, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, some w149, none, none, some w12606, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, some w11153, some w7301, none, none,
  none, none, none, none, none, none, some w1670, some w11190, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25026
]
private def group18_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 251662788385, 298089816865, 371290899505, 434926880545, 508224447265, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728069730835, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 728067286885, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 662249636950, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27188110113, 0, 0,
  40926266145, 45504358177, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 0, 0, 41390602309, 45507285829, 0, 0, 0,
  0, 0, 0, 0, 0, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 1737073441, 0,
  0, 2554685217, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 2557612869, 2844205893, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2737275990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2725663881
]⟩

private def group18_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014769191, group18_pathWords45, 2, [0, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords45.checked 18039014769191 = true from checked_of_cells (cells := group18_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, some w38, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, some w25,
  some w6538, some w322, some w921, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w215, none, none, none, none, none, none, some w4, none, some w127,
  some w15679, some w568, none, none, none, none, none, none, some w5, none, some w898, none,
  none, none, none, none, none, none, none, some w6, some w4861, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w202, some w245, some w10173, some w1375,
  some w79, some w283, none, none, some w17, some w51, some w203, some w258, some w708, none, some w267, none,
  none, none, none, some w158, some w1120, some w1373, some w2020, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1587, some w1130, none, none, none, none,
  none, some w87, some w21, some w1066, some w6152, some w5874, none, none, none, none, none, none,
  some w96, some w23, some w7951, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17692, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group18_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 661982300005, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 661982311510, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 661982299495, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 22675039009, 27188110113, 31764003361, 36344965681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 22675038739, 27188109843,
  31764027939, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41373894469, 45503104869, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41376314454, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586019653, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group18_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039023354391, group18_pathWords46, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords46.checked 18039023354391 = true from checked_of_cells (cells := group18_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells47 : List (Option (WordWitness 10)) := [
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
  none, some w1703, some w2737, none, some w6409, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750, none, some w1670, none, none, none, none, none,
  none, none, none, none, some w24758
]
private def group18_pathWords47 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 1699185441, 1985250081,
  0, 2557753889, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862, 0, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585868359
]⟩

private def group18_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039023354407, group18_pathWords47, 3, [0, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords47.checked 18039023354407 = true from checked_of_cells (cells := group18_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1591, some w132, none, some w614, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, some w25,
  none, some w9430, some w921, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w245, some w2750, some w1375,
  some w79, some w41, none, none, some w17, some w273, some w15, some w258, some w3158, none, none, none,
  none, none, none, some w1052, some w111, some w1373, some w9249, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6156, some w5857, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group18_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 443799937555, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27188110113, 31483077409, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27188110098, 31483077394,
  0, 0, 0, 0, 0, 0, 18648506899, 23211909651, 27188109843,
  31483077139, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391785814, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group18_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039015227927, group18_pathWords48, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords48.checked 18039015227927 = true from checked_of_cells (cells := group18_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w100, some w440, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w3270, some w275, some w526,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w289, none, some w85, some w142,
  none, none, none, some w158, some w111, some w2597, some w1158, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, none, none, none, none, none, none, none, none,
  some w862, some w23, some w7399, some w1069, none, none, none, none, none, none, none, some w1053,
  some w35, none, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, some w1008,
  none, none, none, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, none, none,
  none, some w5792, none, none, none, none, none, none, none, none, none, some w3382
]
private def group18_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444690813985, 508292641825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27256304673, 31768290081, 36344969761,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31768290066,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31768289811, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41373882486, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 1166648097, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 0, 0, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844078372
]⟩

private def group18_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031481143, group18_pathWords49, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group18_pathWords49.checked 18039031481143 = true from checked_of_cells (cells := group18_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, some w614, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w25,
  none, some w3078, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w112, none, some w3197, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w4764, some w209, some w14, some w9233, some w275, some w1375,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w289, none, some w15304, some w1132,
  none, none, none, some w158, some w111, none, some w1158, none, some w16, some w1251, none, none,
  none, none, some w73, some w406, some w956, some w11410, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, some w4371, some w1069, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w193, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w12728,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group18_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690744595, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508292641060, 0, 654820063780, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13599536721, 18630613537, 23211909921, 27788585521, 31768290081, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31768290066,
  0, 40926253986, 45507563826, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36344773156, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41391577206, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2557891617, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2844070692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group18_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031480919, group18_pathWords50, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords50.checked 18039031480919 = true from checked_of_cells (cells := group18_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w633, none, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w3830, some w275, some w526,
  some w80, some w1037, none, none, some w183, some w51, some w15, some w1763, some w289, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, some w1158, none, none, some w176, none, none,
  none, none, some w264, some w1571, some w2256, none, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, none, none, none, none, none, none, none, none, none,
  some w159, some w174, some w2151, some w1793, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, some w1008,
  none, none, none, none, none, some w1538, none, none, none, some w2064, none, none,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12729
]
private def group18_pathWords51 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  508292636980, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45507564081, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 31768290066,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  31768289811, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 41390594166, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 1166648097, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844074292
]⟩

private def group18_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031480999, group18_pathWords51, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords51.checked 18039031480999 = true from checked_of_cells (cells := group18_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, some w9435, none, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w13337, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w699, none, some w8073, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, some w436, some w10113, some w15, some w8482, some w289, some w913, some w124, some w88,
  none, none, none, some w14897, some w111, some w11308, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, some w1109, some w11500, some w13177, none, none, none, none,
  none, some w400, some w86, none, some w11517, none, none, none, none, none, none, none,
  some w479, some w90, some w4371, some w2081, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, some w2064, none, none,
  none, none, none, none, none, none, none, some w4748
]
private def group18_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 507147491890, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 507147491875,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508292641300, 0, 662265296980, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 15729124626, 17554774578, 23211909906, 26111154738, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 17554774563, 23211909651, 26111154723,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 36946712148, 41374087252, 43790006356, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41391581061, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391577206, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 1166648082, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827
]⟩

private def group18_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031481935, group18_pathWords52, 3, [1, 2, 3]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group18_pathWords52.checked 18039031481935 = true from checked_of_cells (cells := group18_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w2365, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w10119, some w14, some w2806, some w275, some w188,
  some w11527, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w3680, none,
  none, none, none, some w158, some w111, none, some w1158, none, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, some w1143, some w10301, some w2550, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w2303, none, none, none, none, none, none, none, some w200,
  some w2393, some w7431, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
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
private def group18_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 661982181460, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18664012321, 23211909921, 26752865313, 31768290081, 36946990113,
  41396176161, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 41396176194, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36945606228, 41396176164, 45505458468, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40890405735, 45505188711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group18_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031485079, group18_pathWords53, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group18_pathWords53.checked 18039031485079 = true from checked_of_cells (cells := group18_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells54 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12729
]
private def group18_pathWords54 : PathTable 10 := ⟨#[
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
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844074292
]⟩

private def group18_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031485095, group18_pathWords54, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group18_pathWords54.checked 18039031485095 = true from checked_of_cells (cells := group18_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells55 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3382
]
private def group18_pathWords55 : PathTable 10 := ⟨#[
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
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844078372
]⟩

private def group18_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031485207, group18_pathWords55, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group18_pathWords55.checked 18039031485207 = true from checked_of_cells (cells := group18_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w13328, none, none, some w228, some w50, none, none, none, some w25,
  none, some w19482, none, none, some w227, some w56, none, none, none, none, some w27, some w13326,
  some w699, some w311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, some w10111, some w51, some w15, some w8494, some w289, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w7871, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, some w2296, some w928, none, none, none, none, none,
  none, some w675, some w86, some w958, none, none, none, none, none, none, none, none,
  some w725, some w90, some w13128, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w10291, some w114,
  none, none, none, none, none, none, none, none, none, some w9381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, some w3052,
  none, none, some w398, none, none, none, none, none, none, some w8395, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group18_pathWords56 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 442722982450, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 442722982435, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 442703190100,
  508292641300, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 15728994066, 18630613554, 23211909906, 27788579746, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27788579491,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391585366, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391584856, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 1703518994,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  1703518739, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group18_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031513615, group18_pathWords56, 3, [1, 2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group18_pathWords56.checked 18039031513615 = true from checked_of_cells (cells := group18_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w633, some w426, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w213, some w209, some w14, some w12862, some w275, some w1586,
  some w80, some w2153, none, none, some w183, some w51, some w15, some w1763, some w289, none, some w85, some w2173,
  none, none, none, some w158, some w111, some w3273, some w1158, none, none, some w176, none, none,
  none, none, some w264, some w1571, some w2256, some w9309, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w159, some w174, some w7949, some w1003, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, some w1008,
  none, none, none, none, none, some w1538, none, none, none, some w2064, none, none,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12729
]
private def group18_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  508292636980, 591129704020, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 15729124641, 18630613537, 23211909921, 27710293281, 31768290081, 36947060001,
  40926266145, 45505475361, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 31768290066,
  0, 40926266130, 45505475346, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  31768289811, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945880884, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 41373890646, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 1166648097, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844074292
]⟩

private def group18_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031612071, group18_pathWords57, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group18_pathWords57.checked 18039031612071 = true from checked_of_cells (cells := group18_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w11634, none, some w8017, some w31137, none, some w32040, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6545,
  some w633, some w426, none, some w705, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, some w433, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w7843, some w209, some w5523, some w26618, some w9246, some w15222,
  some w80, some w2153, none, none, some w183, some w11264, none, some w9231, none, none, some w85, some w2173,
  none, none, none, some w158, some w111, none, some w1158, none, some w15319, none, none, none,
  none, none, some w264, some w1571, some w2256, some w1522, some w28687, some w10363, none, none, none, none,
  none, some w308, some w169, some w7375, some w1182, some w2128, none, none, none, none, none, none,
  some w27073, some w174, some w7949, some w8635, none, none, none, none, none, none, none, some w5835,
  some w9340, some w15491, none, none, none, none, none, none, none, none, some w28688, some w161,
  none, none, none, none, none, none, none, none, none, some w29097, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23509,
  none, none, some w11102, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24109, none, none, some w12731,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25717
]
private def group18_pathWords58 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289748326945, 0, 443259853345, 517982278705, 0, 662070383665,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443206506580,
  508292636980, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728085238375, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 14870420001, 18630613537, 22606813729, 26484429873, 30942992929, 36945941553,
  40926266145, 45505475361, 0, 0, 14049315234, 18109270434, 0, 27703740834, 0,
  0, 40926266130, 45505475346, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 41379398979, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945753684, 41379268404, 45505454388, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945949509, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 30942992934, 36945605718, 41373890646, 45505327398, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 40890471015, 45505454391, 0,
  0, 0, 0, 0, 0, 0, 0, 41379378264, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43594761609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1131959841, 0, 0, 1985518113,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018910516, 0, 0, 2844090932, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844090935
]⟩

private def group18_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764153707047, group18_pathWords58, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group18_pathWords58.checked 17764153707047 = true from checked_of_cells (cells := group18_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w11634, some w704, some w8017, some w5067, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6545,
  some w633, some w426, some w2365, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w7843, some w12780, some w5523, some w12847, some w9246, none,
  some w80, some w2153, none, none, some w183, some w11264, some w4329, some w9231, some w11351, none, some w85, some w2173,
  none, none, none, some w158, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, some w1143, some w1226, some w9365, none, none, none, none,
  none, some w308, some w169, some w1218, some w8578, none, none, none, none, none, none, none,
  some w336, some w174, some w7949, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, some w1895, some w11102, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7780, some w1788, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11112
]
private def group18_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289748326945, 361691126305, 443259853345, 507684362785, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443206506580,
  508292636980, 591129704020, 661982181460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 14870420001, 18091645473, 22606813729, 26648025633, 30942992929, 0,
  40926266145, 45505475361, 0, 0, 14049315234, 18109270434, 22605695394, 27703740834, 31730272674,
  0, 40926266130, 45505475346, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945606228, 41373890132, 43506890836, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 41373886341, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373890646, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 1736786721, 1985518113,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703518772, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023366966
]⟩

private def group18_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764153709095, group18_pathWords59, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group18_pathWords59.checked 17764153709095 = true from checked_of_cells (cells := group18_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w2259,
  some w633, some w97, none, some w19971, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w209, some w14, some w3830, some w275, some w526,
  some w80, some w7994, none, none, some w183, some w51, some w15, some w1550, some w289, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, some w26803, some w1158, some w2150, none, some w2682, none, none,
  none, none, some w264, some w1571, some w2256, some w407, some w18867, some w19298, none, none, none, none,
  none, some w308, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, some w15488, none, none, none, none, none, none, none, none, some w2897, some w161,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w8441, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group18_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 442939119700,
  508292636980, 591146415700, 0, 728087601460, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613537, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45505475121, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 31768290066,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27693516099,
  31768289811, 36946011459, 0, 45505475091, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36946736724, 40892834100, 45505475124, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 45505327399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2735896662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group18_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031546407, group18_pathWords60, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group18_pathWords60.checked 18039031546407 = true from checked_of_cells (cells := group18_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w5053, some w4835, none, some w30661, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w1219,
  none, some w1350, none, none, none, none, none, none, none, none, some w77, some w490,
  some w633, some w7000, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w6999, some w3883, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w3003, none, none, none, none, none,
  none, none, none, none, none, some w4431, none, none, none, none, none, none,
  none, none, none, none, none, some w9198, some w7842, some w9211, some w14950, some w10149, some w27091, none,
  some w80, some w1335, none, none, some w9200, some w11263, none, some w26817, none, none, some w85, some w1348,
  none, none, none, some w9212, some w1120, some w12863, some w6912, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, some w10233, some w10284, none, none, none, none, none,
  none, some w752, some w169, some w3282, some w2299, none, none, none, none, none, none, none,
  some w862, some w174, some w15317, some w10307, none, none, none, none, none, none, none, some w7923,
  some w167, none, none, none, none, none, none, none, none, none, some w10286, some w9364,
  none, none, none, none, none, none, none, none, none, some w10311, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7780, some w1788, some w6856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7787, some w6406, none, none, none, none, none, none,
  none, none, none, some w14658
]
private def group18_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 225323817505, 289213553185, 0, 443511511585, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 306646196755, 0, 443548279315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508292636980, 591129695860, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129695350, 661982050390, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982049880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108148105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434149169, 14302091809, 19165387297, 22355155489, 27721767457, 31194651169, 0,
  40926266145, 45507433249, 0, 0, 14082738594, 18075847074, 0, 27719469474, 0,
  0, 40926266130, 45507433234, 0, 0, 0, 19165387299, 22675038739, 27721767459,
  31231418899, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945745524, 41373881972, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945741669, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41376053334, 43506759766, 0, 0,
  0, 0, 0, 0, 0, 36945605959, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376052824, 43506759256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541554569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703518772, 2023366964, 2309100372, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367510, 2309100374, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100359
]⟩

private def group18_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764153836327, group18_pathWords61, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group18_pathWords61.checked 17764153836327 = true from checked_of_cells (cells := group18_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w383, none, some w387, none, none, none, none, none, none,
  some w26, some w382, some w7442, some w386, some w9435, none, some w228, some w50, none, none, none, some w1219,
  some w10383, some w1350, some w13337, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, some w8073, none, none, none, none, none, none, some w31, none, some w5620,
  none, none, none, none, none, none, none, none, some w30846, none, some w5356, none,
  none, none, none, none, none, none, none, some w5083, none, none, none, none,
  none, none, none, none, none, none, some w32100, none, none, none, none, none,
  none, none, none, none, none, some w32521, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w9211, some w202, some w10149, some w2254, none,
  none, none, none, none, none, some w10113, some w203, some w8482, some w2253, some w913, some w124, some w88,
  none, none, none, some w14897, some w1120, some w11308, some w6912, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, some w1109, some w11500, some w13177, none, none, none, none,
  none, some w675, some w86, some w15220, some w9354, none, none, none, none, none, none, none,
  some w27107, some w90, some w15315, some w11570, none, none, none, none, none, none, none, some w13027,
  some w7955, none, none, none, none, none, none, none, none, none, some w28662, some w29210,
  none, none, none, none, none, none, none, none, none, some w29027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8395, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group18_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 306646197025, 0, 443548279585, 0, 0, 0,
  0, 0, 0, 251665994770, 306646197010, 369710635570, 443548279570, 507147491890, 0,
  654820250530, 728121033010, 0, 0, 0, 306646196755, 369710635555, 443548279315, 507147491875,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662265296980, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147394885, 0, 0, 0, 0, 0, 0,
  0, 0, 499702706710, 0, 662265165910, 0, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265295960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700640085385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19165387297, 22675039009, 27721767457, 31231419169, 0,
  0, 0, 0, 0, 0, 17554774578, 22675038994, 26111154738, 31231419154,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 17554774563, 22675038739, 26111154723,
  31231418899, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 36946712148, 41374087252, 43790006356, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945618757, 41391580997, 0, 0, 0, 0,
  0, 0, 0, 31231418902, 36946711638, 41373956182, 43789875286, 0, 0,
  0, 0, 0, 0, 0, 36945618247, 41391580487, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41374086232, 43790005336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43510089097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1703518739, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group18_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031744015, group18_pathWords62, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group18_pathWords62.checked 18039031744015 = true from checked_of_cells (cells := group18_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w5053, some w11634, none, some w8017, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w1219,
  none, some w1350, none, none, none, none, none, none, none, none, some w77, some w6545,
  some w633, some w426, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w3435, some w3883, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w3003, none, none, none, none, none,
  none, none, none, none, none, some w4431, none, none, none, none, none, none,
  none, none, none, none, none, some w25903, some w25990, some w9211, some w5523, some w10149, some w9246, none,
  some w80, some w11622, none, none, some w9200, some w11264, none, some w9231, none, none, some w85, some w11621,
  none, none, none, some w9212, some w1120, some w12863, some w6912, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w5833, some w2299, none, none, none, none, none, none, none,
  some w336, some w174, some w8579, some w10307, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w28654, some w9364,
  none, none, none, none, none, none, none, none, none, some w29001, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7780, some w1788, some w24433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14566, some w3957, none, none, none, none, none, none,
  none, none, none, some w14658
]
private def group18_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 225323817505, 289748326945, 0, 443259853345, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 306646196755, 0, 443548279315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443206506580,
  508292636980, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 661982050390, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982049880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108148105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434018609, 14836865569, 19165387297, 22606813729, 27721767457, 30942992929, 0,
  40926266145, 45505344289, 0, 0, 14082738594, 18109270434, 0, 27703740834, 0,
  0, 40926266130, 45505344274, 0, 0, 0, 19165387299, 22675038739, 27721767459,
  31231418899, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606469, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373889622, 43506759766, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373889624, 43506759256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506943369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703518772, 2023366964, 2309100404, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1932171350, 2309108822, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100359
]⟩

private def group18_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764153967143, group18_pathWords63, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group18_pathWords63.checked 17764153967143 = true from checked_of_cells (cells := group18_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch66 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group18_seed0, group18_seed1, group18_seed2, group18_seed3, group18_seed4, group18_seed5, group18_seed6, group18_seed7, group18_seed8, group18_seed9, group18_seed10, group18_seed11, group18_seed12, group18_seed13, group18_seed14, group18_seed15, group18_seed16, group18_seed17, group18_seed18, group18_seed19, group18_seed20, group18_seed21, group18_seed22, group18_seed23, group18_seed24, group18_seed25, group18_seed26, group18_seed27, group18_seed28, group18_seed29, group18_seed30, group18_seed31, group18_seed32, group18_seed33, group18_seed34, group18_seed35, group18_seed36, group18_seed37, group18_seed38, group18_seed39, group18_seed40, group18_seed41, group18_seed42, group18_seed43, group18_seed44, group18_seed45, group18_seed46, group18_seed47, group18_seed48, group18_seed49, group18_seed50, group18_seed51, group18_seed52, group18_seed53, group18_seed54, group18_seed55, group18_seed56, group18_seed57, group18_seed58, group18_seed59, group18_seed60, group18_seed61, group18_seed62, group18_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
