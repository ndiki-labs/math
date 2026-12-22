module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment013


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group27_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w59, some w107, none, some w1046, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w2211, some w188,
  some w1483, some w41, none, none, some w17, some w359, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group27_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 32373957665, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group27_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559181847, group27_pathWords0, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group27_pathWords0.checked 17901559181847 = true from checked_of_cells (cells := group27_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w823, some w84, some w431, some w9464, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, none, some w4041, none, none, none, none, none, some w3705, none, some w252,
  none, some w154, none, none, none, none, none, none, none, none, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w202, some w2075, some w2751, some w1286,
  some w80, some w1335, none, none, some w3142, some w51, some w203, some w692, some w1387, some w10242, some w85, some w1348,
  none, none, none, none, none, none, none, none, some w2895, some w5300, none, none,
  none, none, some w7313, some w5247, some w582, some w266, some w5566, some w1196, none, none, none, none,
  none, some w6105, some w3984, some w4358, some w1182, some w919, none, none, none, none, none, none,
  none, none, some w5843, some w8640, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  some w4962, none, none, none, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group27_pathWords1 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 361760323105, 434991899425, 517983196705, 591150741025, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 0, 728120824660, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 1417189937, 0, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group27_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559237415, group27_pathWords1, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group27_pathWords1.checked 17901559237415 = true from checked_of_cells (cells := group27_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w1189, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w6564, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, some w694,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w700,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w3389, some w281, some w188,
  some w1646, some w1335, none, none, some w17, some w51, some w203, some w5529, some w851, some w607, some w1621, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w546, none, none, none, none,
  none, some w239, some w86, some w2601, some w564, some w1675, none, none, none, none, none, none,
  some w232, some w90, some w1708, some w1923, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, none, none, none, some w17956, none, none,
  none, none, none, none, none, none, none, some w17957
]
private def group27_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591150871585, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 591150871570,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 26752873505, 32373953569, 36946990113,
  40924177185, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 26752873490, 32373953554,
  36946990098, 40924177170, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 40926126405, 45507420469, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40923960150, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 0, 0, 0, 2844213557, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213558
]⟩

private def group27_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559239455, group27_pathWords2, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group27_pathWords2.checked 17901559239455 = true from checked_of_cells (cells := group27_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w1189, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w202, some w448, some w281, some w8555,
  some w80, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w2340, some w85, some w1348,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1692, some w896, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5765, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, some w631, none, none, none, none,
  none, none, none, none, none, some w5491
]
private def group27_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591150871585, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 22675039009, 27793175585, 32373953569, 36946921249,
  40926266145, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946929474, 40926266130, 45507433234, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1403619105, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486
]⟩

private def group27_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559300919, group27_pathWords3, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords3.checked 17901559300919 = true from checked_of_cells (cells := group27_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells4 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w1967, some w3056, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w9226, some w21, some w1692, some w3679, some w1675, none, none, none, none, none, none,
  some w1283, some w13040, some w5843, some w6969, none, none, none, none, none, none, none, some w10243,
  some w2024, none, none, none, none, none, none, none, none, none, some w10298, some w1769,
  none, none, none, none, none, none, none, none, none, some w10334, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5765, some w149, none, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12509, none, some w631, none, none, none, none,
  none, none, none, none, none, some w14628
]
private def group27_pathWords4 : PathTable 10 := ⟨#[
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
  36946929474, 0, 45507433234, 0, 0, 0, 18625300899, 23123691939, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 26381687349, 32373936709, 36946650949, 41390597957, 45507420469, 0, 0, 0,
  0, 0, 0, 32373953574, 36946921254, 40924164390, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 36946928199, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395037304, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845306249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1403619105, 1737073441, 0,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1652070965, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269458726
]⟩

private def group27_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559302935, group27_pathWords4, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords4.checked 17901559302935 = true from checked_of_cells (cells := group27_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w6565, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w549, none, some w207, none, none, none, none,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w3389, some w1503, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w5529, some w254, some w607, some w1621, some w88,
  none, none, none, none, some w767, some w277, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w239, some w86, some w1553, some w564, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w1923, none, none, none, none, none, none, none, some w1355,
  some w4373, none, none, none, none, none, none, none, none, none, some w1449, some w3173,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769
]
private def group27_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591151843105, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 591146538610,
  0, 728118944530, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 26752873505, 32373957953, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 26752873490, 32373957954,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 0, 22567946659, 27181681059,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946997829, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597
]⟩

private def group27_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559304735, group27_pathWords5, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group27_pathWords5.checked 17901559304735 = true from checked_of_cells (cells := group27_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, some w84, none, some w6565, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w6564, none, some w207, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w905, none, some w11782,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, some w203, some w5529, none, none, none, some w1348,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3652, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, none, none, none, some w11626, none, none, none, none, none, none,
  none, none, none, some w10366, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3375, some w2380, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23707, some w1569, none, none, none, some w6075,
  none, none, none, none, none, some w5769, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group27_pathWords6 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 434991899425, 0, 591151843105, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 591150871570,
  0, 728118944530, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116577590, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 22675038994, 26752873490, 0,
  0, 0, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 0, 0, 0, 45507416629, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507416630, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 1417189938, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680692, 1737073428, 0, 0, 0, 2740351508, 0, 0, 0,
  0, 0, 1672054597, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group27_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559304975, group27_pathWords6, 2, [1, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords6.checked 17901559304975 = true from checked_of_cells (cells := group27_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w1189, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, some w905, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w202, some w3389, some w281, some w188,
  some w1646, some w1335, none, none, some w17, some w51, some w203, some w692, some w254, some w2340, some w1621, some w1348,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w1923, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5765, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group27_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591150871585, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 22675039009, 26752873505, 32373953569, 36946990113,
  40924177185, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36946929474, 40924177170, 45507433234, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1403619105, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group27_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559304983, group27_pathWords7, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group27_pathWords7.checked 17901559304983 = true from checked_of_cells (cells := group27_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w499, none, some w11, none, none,
  some w26, some w2, some w1361, some w83, none, some w549, none, some w50, none, none, none, none,
  some w4397, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, some w833, some w1176,
  none, some w7513, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, none, none, some w2387, none, none,
  none, some w41, none, none, some w1478, none, none, some w2386, none, none, none, some w88,
  none, none, none, none, none, some w6108, none, none, none, some w445, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5051, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, some w7762, none,
  none, some w149, none, none, none, some w1843, none, none, some w4532, none, none, some w312,
  none, none, none, some w2964, none, none, none, none, none, some w17345, none, none,
  none, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7836
]
private def group27_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 0, 728116696165, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 0, 0, 26970006305, 0, 0,
  0, 45507564577, 0, 0, 15729124370, 0, 0, 26970006290, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 26862913955,
  0, 0, 0, 45507559955, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 983069729, 0, 0, 1737073441, 0,
  0, 0, 2844222497, 0, 0, 983069714, 0, 0, 1737073426,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  1680312739, 0, 0, 0, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205382
]⟩

private def group27_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559308831, group27_pathWords8, 2, [0, 1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords8.checked 17901559308831 = true from checked_of_cells (cells := group27_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w721, none, some w13, none, none,
  none, some w2, some w1361, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w8759, none, none, none, none, none, none, some w5, some w905, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, none, some w202, some w2387, none, none,
  none, some w1275, none, none, none, none, some w203, some w2386, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, none, some w1100, none, none, none, none, none, none,
  none, none, none, some w7995, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w4962, some w149, none, none, none, some w1944, none, none, none, none, some w2380, some w312,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w7301, none, none,
  none, none, none, none, none, none, none, some w12738
]
private def group27_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728116573285, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 0, 22675039009, 26970006305, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 22675038994, 26970006290, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507285830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417189937, 1737073441, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844205893, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205894
]⟩

private def group27_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559308855, group27_pathWords9, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords9.checked 17901559308855 = true from checked_of_cells (cells := group27_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1125, none, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w7471, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w31645, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, none, some w139, none, some w2075, none, some w28082,
  none, none, none, none, none, some w51, none, some w692, none, some w28074, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w1820, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, some w2110,
  none, some w149, none, some w751, none, none, none, none, none, some w3375, none, some w312,
  none, some w12587, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w2661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group27_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146738980, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146730070, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 0, 18630613553, 0, 27186993713, 0, 36946728049,
  0, 0, 0, 0, 0, 18630613554, 0, 27186993714, 0,
  36946670674, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36946671188, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 1200202529, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 2309166914, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group27_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559267991, group27_pathWords10, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords10.checked 17901559267991 = true from checked_of_cells (cells := group27_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w6981,
  none, some w7002, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w2263, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10101, none, some w1443, none, some w1688, none, some w8555,
  none, none, none, none, none, some w4563, none, some w4569, none, some w28104, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w1585, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, some w2110,
  none, some w149, none, some w2067, none, none, none, none, none, some w3375, none, some w312,
  none, some w12587, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491
]
private def group27_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  0, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9751402609, 0, 18583488289, 0, 27173422881, 0, 36946921249,
  0, 0, 0, 0, 0, 18583488274, 0, 27173422866, 0,
  36946921234, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36946929444, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 1200202529, 0, 1737073441, 0,
  2309182497, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 2309166914, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486
]⟩

private def group27_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559333655, group27_pathWords11, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords11.checked 17901559333655 = true from checked_of_cells (cells := group27_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w6565, none, some w208, none, none,
  none, some w2, none, some w83, none, some w13391, none, some w207, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w790, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w3389, none, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w692, some w254, some w9323, some w1621, some w3692,
  none, none, none, none, some w1741, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3844, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w3669, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1923, none, none, none, none, none, none, none, some w1355,
  some w4614, none, none, none, none, none, none, none, none, none, some w1449, some w6175,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4962, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, none, none, none, some w12674, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group27_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591151843105, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591151843090,
  0, 728118944530, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 26752873505, 0, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36946990194, 40924177170, 45507434034, 0, 0, 0, 0, 22583675299, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946997540, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417189937, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 0, 0, 0, 2741441093, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group27_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559337495, group27_pathWords12, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group27_pathWords12.checked 17901559337495 = true from checked_of_cells (cells := group27_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w1125, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, some w745, none, none, none, none, none, none,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, some w211, some w3310,
  none, some w9507, none, none, none, none, none, none, some w5, some w3001, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, none, some w8552,
  some w79, some w41, none, none, some w17, some w359, some w203, some w2386, none, some w6930, some w1694, none,
  none, none, none, none, some w1741, some w7862, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w87, some w21, some w7927, some w6501, some w1241, none, none, none, none, none, none,
  some w321, some w18729, some w1200, some w5596, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w4962, none, none, some w751, none, none, none, none, none, none, some w2380, none,
  none, some w12587, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group27_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 0, 728115651685, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398230, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 0, 36946724465,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  36946671170, 41390925122, 0, 0, 0, 0, 0, 22583675299, 26878642595,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946671173, 41391584837, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946712390, 40920884310, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417189937, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 2309166914, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group27_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559276055, group27_pathWords13, 3, [0, 1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group27_pathWords13.checked 17901559276055 = true from checked_of_cells (cells := group27_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w107, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w473, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w3389, some w1503, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w5529, some w254, some w607, some w1621, some w88,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2601, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1923, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, none, none, none, some w4761, none, none,
  none, none, none, none, none, none, none, some w17957
]
private def group27_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591152960545, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 591152960530,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 26752873505, 32373957953, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 26752873490, 32373957954,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 0, 0, 0, 2844209477, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213558
]⟩

private def group27_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559370271, group27_pathWords14, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group27_pathWords14.checked 17901559370271 = true from checked_of_cells (cells := group27_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w107, none, some w13, none, none,
  none, some w2, some w1361, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, none, some w202, some w2387, none, none,
  none, some w1275, none, none, none, none, some w203, some w2386, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, none, some w189, none, none, none, none, none, none,
  none, none, none, some w1487, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w4962, some w149, none, none, none, some w1944, none, none, none, none, some w2380, some w312,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group27_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 0, 22675039009, 26970006305, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 22675038994, 26970006290, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417189937, 1737073441, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group27_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559374391, group27_pathWords15, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords15.checked 17901559374391 = true from checked_of_cells (cells := group27_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, some w3873, some w19695, none, some w13, none, none,
  none, some w1797, some w136, some w2032, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, some w2913,
  none, some w3012, none, none, none, none, none, none, some w5, some w185, none, some w19982,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, some w15, some w303, none, none, none, some w993,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, none, none, some w1626, none, none, none, none,
  none, some w87, none, none, none, some w4388, none, none, none, none, none, none,
  none, none, none, some w19321, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, some w7778, some w312,
  none, none, none, some w7838, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, some w3819,
  none, none, none, none, none, some w1614, none, none, none, some w14858, none, none,
  none, none, none, none, none, none, none, some w25744
]
private def group27_pathWords16 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 517983265825, 591150933025, 0,
  728121033505, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119841350, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507559989, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507490374, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 1468637970, 1737073426,
  0, 0, 0, 2844218130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844222517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844218182
]⟩

private def group27_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559505719, group27_pathWords16, 2, [1, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords16.checked 17901559505719 = true from checked_of_cells (cells := group27_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w5559,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w1199, some w85, some w993,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1585, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1195, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group27_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36946859809,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36946859634, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946929444, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group27_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559563063, group27_pathWords17, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group27_pathWords17.checked 17901559563063 = true from checked_of_cells (cells := group27_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, some w31670, none, some w13, none, none,
  none, some w1797, some w136, some w2032, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w8759, none, none, none, none, none, none, some w5, some w9462, none, some w758,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, some w14, some w302, none, some w5559,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, some w407, none, none, none, none, none, none,
  none, some w87, none, some w2677, none, none, none, none, none, none, none, none,
  none, some w11446, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  some w3806, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, some w5494, none, none,
  none, none, none, none, none, some w1614, none, some w631, none, none, none, none,
  none, none, none, none, none, some w4974
]
private def group27_pathWords18 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 591149815585, 0,
  728121033505, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728116573285, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415430, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 23211909921, 27238441761, 0, 36946859809,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 36946736709, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946736454, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 1468637985, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165638
]⟩

private def group27_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559570999, group27_pathWords18, 2, [0, 3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords18.checked 17901559570999 = true from checked_of_cells (cells := group27_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, some w59, some w4650, none, some w19986, none, none,
  none, some w1797, some w136, some w2032, none, none, none, some w19985, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w4663, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w18, none, none, none, none, none, none, some w5, some w9462, none, some w4442,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w2211, some w188,
  some w18887, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w6934, some w18886, some w4627,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w18742, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w321, some w11446, some w5565, some w5301, none, none, none, none, none, none, none, some w1355,
  some w6497, none, none, none, none, none, none, none, none, none, some w1449, some w6169,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group27_pathWords19 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 517983327265, 591151977505, 0,
  728119927585, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 728119927570, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415430, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373957665, 36946990113,
  40925160225, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946998594, 40925160210, 45507502866, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946990884, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946736454, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774141816,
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

private def group27_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559575063, group27_pathWords19, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group27_pathWords19.checked 17901559575063 = true from checked_of_cells (cells := group27_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w1125, none, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w311, none, none, none, none, none, none, none, some w4, none, some w6208,
  none, none, none, none, none, none, none, none, some w5, some w31667, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, some w14, some w302, none, some w8551,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, some w1820, none, none, none, none, none, none,
  none, some w87, none, some w958, none, none, none, none, none, none, none, none,
  none, some w23, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  some w3806, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, some w11133, none, none,
  none, none, none, none, none, some w1614, none, some w631, none, none, none, none,
  none, none, none, none, none, some w2658
]
private def group27_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591147587185, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591149537110, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 23211909921, 27238441761, 0, 36946724209,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946671188, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 36946712421, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 1468637985, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 2309166932, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646
]⟩

private def group27_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559530039, group27_pathWords20, 2, [0, 3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords20.checked 17901559530039 = true from checked_of_cells (cells := group27_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w7471, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w8551,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, some w10236, some w1694, none,
  none, none, none, some w6441, some w1741, some w7319, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w28076, some w11513, some w8637, none, none, none, none,
  none, some w146, some w21, some w958, none, some w1241, none, none, none, none, none, none,
  some w159, some w23, some w1200, some w5597, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w2661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group27_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146738980, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946724209,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36946670914, 41390925122, 0, 0, 0, 0, 18557143459, 22583675299, 27147078051,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36946670884, 41390925092, 45507228244, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946712421, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40920884310, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group27_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559530135, group27_pathWords21, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group27_pathWords21.checked 17901559530135 = true from checked_of_cells (cells := group27_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w31648, none, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, some w31647, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w414, some w274, none, some w302, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10115, none, some w8484, none, none, none, some w333, none, none,
  none, none, none, some w22, none, none, none, some w6187, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w2485,
  none, some w149, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11052, none, some w14537, none, none,
  none, some w2115, none, none, none, none, none, some w472, none, none, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9190
]
private def group27_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146735140, 0, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146734630, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729120289, 18648507169, 0, 27238441761, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 17823140259, 0, 26379520419,
  0, 0, 0, 45507494419, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507225172, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1165531697, 0, 1737073441, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1108838819, 0,
  1645709731, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201766
]⟩

private def group27_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559532055, group27_pathWords22, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords22.checked 17901559532055 = true from checked_of_cells (cells := group27_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w31678, none, some w4663, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w188,
  some w6948, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w28114, some w4802, some w4627,
  none, none, none, none, some w1741, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w3844, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, some w958, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w4614, none, none, none, none, none, none, none, none, none, some w355, some w6175,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w25183,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14850
]
private def group27_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591151853860, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946990113,
  41396163617, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946990866, 40920900930, 45507502866, 0, 0, 0, 0, 22583675299, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946997540, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2741334308, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201526
]⟩

private def group27_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559534103, group27_pathWords23, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group27_pathWords23.checked 17901559534103 = true from checked_of_cells (cells := group27_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, some w31652, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, some w745, none, none, none, none, none, none,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w311, none, none, none, none, none, none, none, some w4, some w211, some w3310,
  none, some w9507, none, none, none, none, none, none, some w5, some w19685, none, some w789,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w8551,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, some w10236, some w1694, none,
  none, none, none, none, some w1741, some w7862, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w87, some w21, some w7927, some w6501, some w1241, none, none, none, none, none, none,
  some w321, some w28077, some w28728, some w5596, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w11133, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4974
]
private def group27_pathWords24 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 591147591025, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 0, 728115651685, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398470, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946724209,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36946670914, 41390925122, 0, 0, 0, 0, 0, 22583675299, 26878642595,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946671173, 41391584837, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946670918, 41391584582, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309166932, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165638
]⟩

private def group27_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559538199, group27_pathWords24, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group27_pathWords24.checked 17901559538199 = true from checked_of_cells (cells := group27_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1644, some w2212,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w246, some w85, some w993,
  none, none, none, some w522, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w1388, some w1554, some w6970, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group27_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373949729, 36947055649,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 40926266130, 45507494674, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36947060004, 40926257460, 45507486004, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group27_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559628471, group27_pathWords25, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group27_pathWords25.checked 17901559628471 = true from checked_of_cells (cells := group27_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w107, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w3717, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1690, some w2212,
  some w418, some w41, none, none, some w436, some w273, some w15, some w303, some w1413, some w3670, none, some w1132,
  none, none, none, some w10114, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w895, some w28126, some w6949, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, some w189, none, none, none, none, none, none,
  some w479, some w23, some w181, some w3416, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11237
]
private def group27_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591152959780, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373941329, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124626, 18648507154, 23211909906, 27238441746, 32373937474,
  36947059986, 0, 45507563826, 0, 0, 0, 17739254179, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373940564, 36947054884, 41397145892, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 40922850390, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209494
]⟩

private def group27_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559628375, group27_pathWords26, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group27_pathWords26.checked 17901559628375 = true from checked_of_cells (cells := group27_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w477, none, some w473, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w2212,
  some w418, some w141, none, none, some w1477, some w273, some w15, some w303, some w851, some w13043, some w1091, some w142,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w1582, some w82, none, none, some w684, some w8642, none, none, none, none,
  none, some w239, some w86, none, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, some w7838, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group27_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36947055649,
  41397146657, 45507564321, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32373953554,
  36947055634, 41397146642, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 40926261780, 45507490324, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 2844218130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group27_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559628575, group27_pathWords27, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group27_pathWords27.checked 17901559628575 = true from checked_of_cells (cells := group27_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w2212,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w246, some w85, some w993,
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
  none, none, none, none, none, none, none, some w8462
]
private def group27_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36947055649,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2844210262
]⟩

private def group27_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559628599, group27_pathWords28, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords28.checked 17901559628599 = true from checked_of_cells (cells := group27_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells29 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w522, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w1388, some w162, some w1626, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group27_pathWords29 : PathTable 10 := ⟨#[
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
  36947060034, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36947060004, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group27_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559628695, group27_pathWords29, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords29.checked 17901559628695 = true from checked_of_cells (cells := group27_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells30 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w522, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w1388, some w343, some w2993, none, none, none, none,
  none, some w146, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, some w17578, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w17579, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group27_pathWords30 : PathTable 10 := ⟨#[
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
  36947060034, 0, 0, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36947060004, 41390601812, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  2309190945, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309190948, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group27_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559693975, group27_pathWords30, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords30.checked 17901559693975 = true from checked_of_cells (cells := group27_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w2212,
  some w418, some w141, none, none, some w17, some w273, some w15, some w303, none, some w246, none, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1585, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1195, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group27_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36947055649,
  41397146657, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946929444, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group27_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559694103, group27_pathWords31, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group27_pathWords31.checked 17901559694103 = true from checked_of_cells (cells := group27_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, some w107, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w1913, none, none, none, none, none, none, some w5, some w9462, none, some w91,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, some w189, none, none, none, none, none, none,
  some w321, some w11446, some w15322, some w1487, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w6063, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4974
]
private def group27_pathWords32 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415430, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946736454, 41390601542, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309191252, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165638
]⟩

private def group27_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559702039, group27_pathWords32, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group27_pathWords32.checked 17901559702039 = true from checked_of_cells (cells := group27_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w1189, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w6564, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, some w397, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w7472, none, some w700,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, some w274, none, some w302, none, none,
  none, some w1335, none, none, none, some w273, none, some w303, none, none, none, some w1348,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w8642, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7997, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, some w2110,
  none, some w149, none, none, none, some w2114, none, none, none, some w3375, none, some w312,
  none, none, none, some w7838, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w12743,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25094
]
private def group27_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 591150871570,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386710, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 18648507169, 0, 27238441761, 0, 0,
  0, 45507433249, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 0, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507490324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507416918, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 2844218130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844218132, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736867158
]⟩

private def group27_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559759647, group27_pathWords33, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords33.checked 17901559759647 = true from checked_of_cells (cells := group27_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w1189, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, some w274, none, some w302, none, none,
  none, some w973, none, none, none, some w273, none, some w303, none, none, none, some w993,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, none, some w1626, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2551, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, some w2110,
  none, some w149, none, none, none, some w1944, none, none, none, some w3375, none, some w312,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12742
]
private def group27_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591150871585, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 18648507169, 0, 27238441761, 0, 0,
  0, 45507494689, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 0, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507490084, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844214049, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844214102
]⟩

private def group27_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559759671, group27_pathWords34, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords34.checked 17901559759671 = true from checked_of_cells (cells := group27_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w721, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, some w202, some w302, none, some w5559,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, some w407, none, none, none, none, none, none,
  none, some w87, none, some w1692, none, none, none, none, none, none, none, none,
  none, some w23, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  some w3806, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, some w5494, none, none,
  none, none, none, none, none, some w1614, none, some w631, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group27_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 22675039009, 27238441761, 0, 36946859809,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 36946650949, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 1468637985, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group27_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559824951, group27_pathWords35, 2, [0, 3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords35.checked 17901559824951 = true from checked_of_cells (cells := group27_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w281, some w9321,
  some w4372, some w1335, none, none, some w17, some w273, some w203, some w303, none, some w2340, none, some w1348,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1585, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w1692, some w896, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w1195, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group27_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 32373953569, 36946932769,
  41395057697, 45507433249, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  36946929474, 0, 45507433234, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946929444, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507285846, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group27_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559825175, group27_pathWords36, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group27_pathWords36.checked 17901559825175 = true from checked_of_cells (cells := group27_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1125, none, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w311, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w3001, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, some w274, none, some w302, none, some w8551,
  none, none, none, none, none, some w273, none, some w303, none, some w10236, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w1820, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, some w2110,
  none, some w149, none, some w751, none, none, none, none, none, some w3375, none, some w312,
  none, some w12587, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w11133, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658
]
private def group27_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398230, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 18648507169, 0, 27238441761, 0, 36946724209,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  36946670914, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36946671188, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 1200202529, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 2309166914, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309166932, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646
]⟩

private def group27_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559792151, group27_pathWords37, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords37.checked 17901559792151 = true from checked_of_cells (cells := group27_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, none, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w203, some w303, none, some w246, none, none,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w1692, some w896, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w6063, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group27_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 0, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  2309190689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309191252, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group27_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559955991, group27_pathWords38, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords38.checked 17901559955991 = true from checked_of_cells (cells := group27_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, some w730, some w600, some w624, none, some w527, some w50, none, none, none, some w5055,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w6985,
  some w4846, none, some w3006, some w580, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w6993, none, some w5353, none,
  none, none, none, none, none, none, none, some w7001, none, some w604, none, none,
  none, none, none, none, none, none, some w7009, none, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w2598, none,
  some w8586, some w1037, none, none, some w436, some w1540, some w15, some w3274, some w1270, none, some w124, some w88,
  none, none, none, some w2534, some w7854, some w755, some w2255, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w7356, some w8553, some w1116, some w920, none, none, none, none,
  none, some w400, some w15071, none, some w9356, some w4387, none, none, none, none, none, none,
  some w18501, some w6931, some w15324, some w1055, none, none, none, none, none, none, none, some w18730,
  some w6945, some w19280, none, none, none, none, none, none, none, none, some w18960, some w6960,
  none, none, none, none, none, none, none, none, none, some w19094, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  some w17471, none, none, some w1641, none, none, none, none, none, none, some w12533, none,
  none, some w17934, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5229
]
private def group27_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 296913176995, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690801940,
  508190892820, 0, 662272697620, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983065110, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 31761930801, 0,
  41392043601, 45507564081, 0, 0, 15729124626, 17556871730, 23211909906, 27793174866, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22035270051, 27180304803,
  31760484771, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941524, 36946728468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793175061, 31696001061, 0, 41392043541, 45507547941, 0, 0, 0,
  0, 0, 0, 32373941526, 36946727958, 41390778486, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946727271, 41391833447, 45502251367, 0,
  0, 0, 0, 0, 0, 0, 0, 41391822456, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793868681, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  2023371090, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 1980926371, 0, 0, 2843890707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843881831
]⟩

private def group27_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168463, group27_pathWords39, 3, [1, 2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group27_pathWords39.checked 17901563168463 = true from checked_of_cells (cells := group27_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w884, some w143, none, none, some w11, none, none,
  some w11632, some w2, none, some w661, some w1117, none, none, none, none, none, none, some w1026,
  some w1252, none, some w19533, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, none, some w2920, some w667, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w1177, none, none, none, none, none, none, some w11700, none, some w3090, none,
  none, none, none, none, none, none, none, some w13386, some w3569, none, none, none,
  none, none, none, none, none, none, some w13426, none, none, none, none, none,
  none, none, none, none, none, some w13454, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6886, some w139, some w14, some w483, some w1690, some w2123,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w1693, some w4613, some w1132,
  none, none, none, some w2534, none, some w18251, some w2255, none, some w16, some w6967, none, none,
  none, none, some w73, some w22, some w5815, some w1109, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w9356, some w1676, none, none, none, none, none, none,
  some w479, some w13035, none, some w6172, none, none, none, none, none, none, none, some w662,
  some w15332, some w19279, none, none, none, none, none, none, none, none, some w5282, some w15395,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w3383,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6866
]
private def group27_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690801745, 508218087985, 0, 0,
  728121033265, 0, 0, 251665978690, 298089816850, 0, 444690797890, 517983003970, 0,
  0, 0, 0, 0, 0, 283826948515, 361337686435, 0, 507162823075,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517983061270, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591147585895, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662268352120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700688983945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15728788833, 18630613553, 23211909921, 27181750833, 32373941329, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36946666818, 41390794626, 45507563826, 0, 0, 0, 18623924643, 0, 26126485923,
  31760484771, 0, 40926265875, 45502191123, 0, 0, 0, 0, 23211909924,
  27793174820, 31696001060, 36946712148, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41392043541, 45507547717, 0, 0, 0,
  0, 0, 0, 32373940566, 36946724118, 0, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391772007, 45502189927, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43793061496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736079497
]⟩

private def group27_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168343, group27_pathWords40, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group27_pathWords40.checked 17901563168343 = true from checked_of_cells (cells := group27_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w100, some w143, none, some w19811, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w7025, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w6994, none, some w62, some w67, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w1177, none, none, none, none, none, none, some w6556, none, none, none,
  none, none, none, none, none, none, none, some w7473, some w3569, some w19959, none, none,
  none, none, none, none, none, none, some w7496, none, none, none, none, none,
  none, none, none, none, none, some w7501, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, some w281, none,
  some w1905, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11349, none, some w1709, some w4186, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w10297, some w1389, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8382, none, some w24147, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w11156, some w7302, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496, some w14768, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17799
]
private def group27_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690813985, 508218087985, 0, 662318516065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728120767810, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983265060, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517983257110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150719335, 662253683335, 728035045735, 0, 0,
  0, 0, 0, 0, 0, 0, 662318487160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701491144585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 32373953569, 0,
  41395058721, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31694821941, 0, 40925999685, 45507547701, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41394905447, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1411947057, 0, 2023372129,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874741, 2844221749, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2740199783,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740327049
]⟩

private def group27_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168535, group27_pathWords41, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group27_pathWords41.checked 17901563168535 = true from checked_of_cells (cells := group27_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, some w477, some w624, none, some w19809, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, none, some w15765, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, some w2252, some w4341, none,
  some w1905, some w141, none, none, some w436, some w1540, some w15, some w3658, some w851, none, some w124, some w142,
  none, none, none, some w2534, some w5242, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w9277, some w1109, some w684, some w4824, none, none, none, none,
  none, some w400, some w11349, none, some w9356, some w4186, none, none, none, none, none, none,
  some w7894, some w90, some w15336, some w15478, none, none, none, none, none, none, none, some w10240,
  some w15280, some w29923, none, none, none, none, none, none, none, none, some w10296, some w114,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  some w11114, none, none, some w1641, none, none, none, none, none, none, some w12533, none,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5229
]
private def group27_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 508216715650, 0,
  662318442370, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728034001255, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 27793175873, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 15729124626, 17556871730, 23211909906, 27793175826, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373954068, 36946712148, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793175061, 31694821941, 0, 41392043541, 45507547701, 0, 0, 0,
  0, 0, 0, 32373953558, 36946711638, 41394710646, 45502125078, 0, 0,
  0, 0, 0, 0, 0, 36946919783, 40839233895, 45502124391, 0,
  0, 0, 0, 0, 0, 0, 0, 41394902648, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  2023372050, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 1980926371, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843881831
]⟩

private def group27_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168591, group27_pathWords42, 3, [1, 2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group27_pathWords42.checked 17901563168591 = true from checked_of_cells (cells := group27_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w884, some w431, none, some w485, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, none, some w2920, some w667, none, none, none, none, none, some w1800, none, none,
  none, some w8094, none, none, none, none, none, none, some w5335, none, some w11749, none,
  none, none, none, none, none, none, none, some w5344, none, some w13487, none, none,
  none, none, none, none, none, none, some w5360, none, none, none, none, none,
  none, none, none, none, none, some w5370, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1501, some w14, some w448, some w1690, some w1286,
  some w80, some w41, none, none, some w436, some w51, some w15, none, some w4351, none, some w85, some w1132,
  none, none, none, none, some w2073, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w4163, some w1225, some w1131, none, none, none, none,
  none, some w400, some w10190, none, some w18894, some w2304, none, none, none, none, none, none,
  some w479, some w11447, none, some w15479, none, none, none, none, none, none, none, some w662,
  some w11522, some w2605, none, none, none, none, none, none, none, none, some w711, some w10329,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12666
]
private def group27_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690801745, 517983196705, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 728120836885, 0, 0, 0, 0,
  0, 0, 517983195430, 0, 662302697590, 0, 0, 0, 0,
  0, 0, 0, 0, 591149732455, 0, 728034907495, 0, 0,
  0, 0, 0, 0, 0, 0, 662302697080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701238503305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18162939425, 23211909921, 27793175585, 32373941329, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  0, 40926266130, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373948949, 0, 40926069525, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946858278, 0, 45502181718, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41393918567, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43827406456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739212937
]⟩

private def group27_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169399, group27_pathWords43, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group27_pathWords43.checked 17901563169399 = true from checked_of_cells (cells := group27_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w431, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w1113, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1501, some w14, some w448, some w1644, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, some w1387, none, some w85, some w204,
  none, none, none, some w1994, some w319, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w8507, some w266, some w1554, some w1196, none, none, none, none,
  none, some w146, some w21, none, some w1182, some w2128, none, none, none, none, none, none,
  some w8522, some w23, some w11523, some w1356, none, none, none, none, none, none, none, some w9318,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w9358, some w37,
  none, none, none, none, none, none, none, none, none, some w9386, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group27_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517983196705, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18162939425, 23211909921, 27793175585, 32373949729, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18562386339, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31761930804, 36946650708, 40926257460, 45507551540, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373949734, 36946650198, 41393924214, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946858599, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41393923704, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827488649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group27_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169463, group27_pathWords44, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group27_pathWords44.checked 17901563169463 = true from checked_of_cells (cells := group27_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, some w143, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  some w2182, none, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, some w3090, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2803, some w14, some w483, some w2598, none,
  some w79, some w41, none, none, some w436, some w51, some w15, some w3274, some w1413, none, some w4613, some w1132,
  none, none, none, some w1994, some w2073, none, some w2255, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w6921, some w4163, some w1225, some w1131, none, none, none, none,
  none, some w400, some w9250, none, some w282, some w2304, none, none, none, none, none, none,
  some w9274, some w3995, some w15324, some w6172, none, none, none, none, none, none, none, some w9313,
  some w4815, some w2605, none, none, none, none, none, none, none, none, some w9352, some w4010,
  none, none, none, none, none, none, none, none, none, some w9377, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w1281,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, some w1198
]
private def group27_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  517983000100, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18625370673, 23211909921, 27181750833, 31761930801, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937474,
  0, 41390794626, 45507563826, 0, 0, 0, 18562386339, 21783611811, 0,
  31760484771, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937444, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31717958421, 0, 41390606181, 45507552021, 0, 0, 0,
  0, 0, 0, 32373937446, 36946662438, 41390778486, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946661991, 41390785127, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41390777976, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777157001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1164411441, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group27_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169495, group27_pathWords45, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group27_pathWords45.checked 17901563169495 = true from checked_of_cells (cells := group27_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w281, some w1286,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1387, none, some w85, some w142,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w1182, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, some w1356, none, none, none, none, none, none, none, some w1468,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7763,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w5787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group27_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32373953569, 36946859553,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373949794,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129740321, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group27_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169591, group27_pathWords46, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group27_pathWords46.checked 17901563169591 = true from checked_of_cells (cells := group27_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w143, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w3559,
  some w2182, none, some w2920, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, some w3090, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w10103, none, some w2803, some w14, some w483, some w281, none,
  some w1905, some w141, none, none, some w436, some w51, some w15, some w3658, some w1413, none, some w4613, some w142,
  none, none, none, none, some w2073, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w11386, some w4163, some w162, some w1131, none, none, none, none,
  none, some w400, some w9250, none, some w282, some w2304, none, none, none, none, none, none,
  some w10191, some w3995, some w15336, some w6172, none, none, none, none, none, none, none, some w10239,
  some w4815, some w2605, none, none, none, none, none, none, none, none, some w10295, some w4010,
  none, none, none, none, none, none, none, none, none, some w10331, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w149, some w6846, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group27_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690813220,
  517983000100, 0, 662252714020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008081, 0, 18625370673, 23211909921, 27181750833, 32373953569, 0,
  41395058721, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373937474,
  0, 41390794626, 45507564306, 0, 0, 0, 0, 21783611811, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373952804, 36946662948, 40926261540, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31717958421, 0, 41390606181, 45507552021, 0, 0, 0,
  0, 0, 0, 32373952806, 36946662438, 41394710646, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946907751, 41390785127, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41394710136, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43840071561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 1737073441, 1982372401,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group27_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169623, group27_pathWords47, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group27_pathWords47.checked 17901563169623 = true from checked_of_cells (cells := group27_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2803, some w14, some w1972, some w281, none,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, none, none, some w142,
  none, none, none, some w1994, some w319, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w282, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w149, some w7788, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group27_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508218087985, 0, 0,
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
  0, 0, 10040678961, 15729124641, 18625370673, 23211909921, 27793175841, 32373953569, 0,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18562386339, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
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

private def group27_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169687, group27_pathWords48, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords48.checked 17901563169687 = true from checked_of_cells (cells := group27_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w5055,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w7463, none, some w15686, some w8761, none, none, none, none, none, some w4, some w3561, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2803, some w14, some w483, some w2598, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w9276, some w1693, none, none,
  none, none, none, some w2534, some w7854, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w3985, some w11444, some w5569, some w1506, none, none, none, none,
  none, some w146, some w8519, some w4794, some w15327, some w4387, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w6515, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8382, none, some w6846, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2282
]
private def group27_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 296913176995, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517983003940, 0, 662253830740, 728120767060, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18625370673, 23211909921, 27181750833, 31761930801, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373937746,
  36946666818, 0, 0, 0, 0, 0, 18623924643, 22035270051, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946666788, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 27793174821, 32373937701, 36946666053, 41390864421, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1411947057, 0, 1982372401,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045
]⟩

private def group27_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563170455, group27_pathWords49, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group27_pathWords49.checked 17901563170455 = true from checked_of_cells (cells := group27_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w59, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w1113, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w448, some w1644, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, some w1763, some w254, none, some w85, some w204,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, none, some w1554, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w11523, some w1356, none, none, none, none, none, none, none, some w200,
  some w35, some w29931, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group27_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517983327265, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27793175585, 32373949729, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 32373957954,
  0, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 0, 40926257460, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41393924214, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45502251879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557883425, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group27_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563171511, group27_pathWords50, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group27_pathWords50.checked 17901563171511 = true from checked_of_cells (cells := group27_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, some w85, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, none, some w162, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w2216, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w7429, none, none, none, none, none, none, none, none, some w140, some w37,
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
private def group27_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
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

private def group27_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563171639, group27_pathWords51, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group27_pathWords51.checked 17901563171639 = true from checked_of_cells (cells := group27_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w483, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w1994, some w319, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w266, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w5768, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group27_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181750833, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36946650708, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1446680609, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group27_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563173527, group27_pathWords52, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group27_pathWords52.checked 17901563173527 = true from checked_of_cells (cells := group27_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, none, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, none, some w142,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w7429, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7765,
  some w5768, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group27_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 0, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161197601, 1446680609, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group27_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563173655, group27_pathWords53, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group27_pathWords53.checked 17901563173655 = true from checked_of_cells (cells := group27_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, none, some w11, none, none,
  none, some w2, some w136, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w3561, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, some w2123,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w9275, some w1693, none, none,
  none, none, none, some w2534, some w18174, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w3985, some w1109, some w5569, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w6515, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5766, none, some w6846, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group27_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373937730,
  36946666818, 0, 0, 0, 0, 0, 18623924643, 22650456483, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946712148, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069681, 0, 1982372401,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group27_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563178519, group27_pathWords54, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group27_pathWords54.checked 17901563178519 = true from checked_of_cells (cells := group27_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, some w485, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, some w2211, some w188,
  some w80, some w1275, none, none, some w17, some w359, some w15, none, some w254, none, some w85, some w1349,
  none, none, none, none, none, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w584, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, some w1356, none, none, none, none, none, none, none, some w376,
  some w35, some w9401, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23663, none, none, none, some w4122, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4121, some w12675, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group27_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 32373957665, 36946990113,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45501985895, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1412855841, 0, 0,
  0, 2557887265, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882949, 2741469765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group27_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563179575, group27_pathWords55, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group27_pathWords55.checked 17901563179575 = true from checked_of_cells (cells := group27_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, some w62, some w801, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w18, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w522, some w5241, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1541, some w4599, some w2214, some w165, none, none, none, none,
  none, some w146, some w11388, some w871, some w160, some w897, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w376,
  some w2896, none, none, none, none, none, none, none, none, none, some w509, some w3292,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11057,
  some w5768, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483
]
private def group27_pathWords56 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 17807411619, 22085601699, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36946650468, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373957669, 36946650213, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1178245153, 1446680609, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612
]⟩

private def group27_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563179671, group27_pathWords56, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group27_pathWords56.checked 17901563179671 = true from checked_of_cells (cells := group27_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, none, none, none, none, none, none, some w4, some w1244, none,
  some w1101, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, none, some w319, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, some w584, some w165, none, none, none, none,
  none, some w87, some w21, some w2813, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11057,
  some w5768, none, some w6400, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group27_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 662249698885, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41392043604, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1178245153, 1446680609, 0, 2023372321,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group27_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563181591, group27_pathWords57, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group27_pathWords57.checked 17901563181591 = true from checked_of_cells (cells := group27_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, some w845, some w624, none, some w527, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w401, some w311, some w3006, some w2134, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, none,
  some w8586, some w1204, none, none, some w436, some w5797, some w15, some w5530, some w6913, none, some w124, some w88,
  none, none, none, some w2534, some w2209, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w1109, some w4816, some w4822, none, none, none, none,
  none, some w400, some w86, some w958, some w9356, some w5290, none, none, none, none, none, none,
  some w479, some w90, some w11520, some w1055, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23636, some w312,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, none, none, some w24824, none, none, none,
  none, none, none, none, none, none, some w24825
]
private def group27_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 591147398740, 662272697620, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  41392043601, 43797407041, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 31760558466,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 23204104611, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946712148, 41392043540, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 41392043541, 43797406021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41392042326, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1366858290, 1737073426,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 0, 0, 2587002645, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2587002646
]⟩

private def group27_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563201103, group27_pathWords58, 3, [1, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group27_pathWords58.checked 17901563201103 = true from checked_of_cells (cells := group27_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1370, some w431, some w1125, some w485, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w311, some w6215, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, some w154, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w9463, none, some w19961, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, none, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w1387, none, some w85, some w204,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w1196, none, none, none, none,
  none, some w87, some w21, some w958, some w6155, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w19305, none, none, none, none, none, none, none, some w115,
  some w10294, some w2028, none, none, none, none, none, none, none, none, some w140, some w7979,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14708, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group27_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434902833265, 517983196705, 591147587185, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591147398740, 662254921300, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591149752855, 0, 728037147415, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 0, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 41390924357, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507228710, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41393938967, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43827753256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586932772, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group27_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563202103, group27_pathWords59, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group27_pathWords59.checked 17901563202103 = true from checked_of_cells (cells := group27_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1370, some w59, some w1125, some w485, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w8026, some w311, some w62, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w3086, none, some w8757, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w448, none, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, none, some w254, none, some w85, some w204,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3844, some w4002, some w165, none, none, none, none,
  none, some w87, some w21, some w958, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w19304, none, none, none, none, none, none, none, some w115,
  some w4614, some w2028, none, none, none, none, none, none, none, none, some w140, some w7979,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group27_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434902833265, 517983327265, 591147587185, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  486012499540, 591147398740, 662249698900, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728035058455, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27793175585, 0, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224630, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41396027927, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43827753256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557883425, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group27_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563204151, group27_pathWords60, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group27_pathWords60.checked 17901563204151 = true from checked_of_cells (cells := group27_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, some w59, some w1125, some w10452, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w311, some w6215, some w2706, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w3086, none, some w8757, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, none, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w4802, none,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3844, some w3409, some w165, none, none, none, none,
  none, some w87, some w21, some w958, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w4614, none, none, none, none, none, none, none, none, none, some w140, some w3413,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group27_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 517983327265, 591147587185, 662336448625,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591147398740, 662254921300, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728035058455, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 0, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40920900930, 0, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946997540, 40920884820, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group27_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563206167, group27_pathWords61, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group27_pathWords61.checked 17901563206167 = true from checked_of_cells (cells := group27_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, some w143, some w1125, none, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, none, none, none, none, some w1369,
  some w13287, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w311, some w6215, some w2706, none, none, none, none, none, some w4, some w1244, some w3085,
  some w32088, some w19974, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, some w8552,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, some w6930, some w1694, none,
  none, none, none, some w14936, some w2209, some w7862, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w6187, none, none, none, none,
  none, some w87, some w21, some w2813, some w6155, some w1241, none, none, none, none, none, none,
  some w321, some w23, some w15329, some w5596, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w15328, some w3413,
  none, none, none, none, none, none, none, none, none, some w13170, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  some w5766, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12484, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7835
]
private def group27_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 362506520995, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591147398740, 662254921300, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146738245, 662254921285, 728115652165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 36946724465,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36946671170, 41390925122, 0, 0, 0, 0, 18909137315, 23204104611, 26878642595,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45507225172, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 41390924357, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390932550, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390924840, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779506825, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 1416069681, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416069651,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844201541
]⟩

private def group27_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563210263, group27_pathWords62, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group27_pathWords62.checked 17901563210263 = true from checked_of_cells (cells := group27_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, some w59, some w1125, some w10452, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, some w3740, none, none, none, some w1369,
  some w13287, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w8026, some w311, some w62, some w3204, none, none, none, none, none, some w4, some w30804, some w3312,
  some w1101, some w18, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w3086, none, some w8757, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, none, none,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w160, some w1241, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w13170, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5768, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24707, some w12674, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group27_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 517983327265, 591147587185, 662336448625,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298082011555, 362506520995, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  486012499540, 591147398740, 662249698900, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 486012499525, 591151960645, 662249698885, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728035058455, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 0, 0,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779506825, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1446680609, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557555269, 2741441093, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741441161
]⟩

private def group27_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563212311, group27_pathWords63, 2, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group27_pathWords63.checked 17901563212311 = true from checked_of_cells (cells := group27_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch42 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group27_seed0, group27_seed1, group27_seed2, group27_seed3, group27_seed4, group27_seed5, group27_seed6, group27_seed7, group27_seed8, group27_seed9, group27_seed10, group27_seed11, group27_seed12, group27_seed13, group27_seed14, group27_seed15, group27_seed16, group27_seed17, group27_seed18, group27_seed19, group27_seed20, group27_seed21, group27_seed22, group27_seed23, group27_seed24, group27_seed25, group27_seed26, group27_seed27, group27_seed28, group27_seed29, group27_seed30, group27_seed31, group27_seed32, group27_seed33, group27_seed34, group27_seed35, group27_seed36, group27_seed37, group27_seed38, group27_seed39, group27_seed40, group27_seed41, group27_seed42, group27_seed43, group27_seed44, group27_seed45, group27_seed46, group27_seed47, group27_seed48, group27_seed49, group27_seed50, group27_seed51, group27_seed52, group27_seed53, group27_seed54, group27_seed55, group27_seed56, group27_seed57, group27_seed58, group27_seed59, group27_seed60, group27_seed61, group27_seed62, group27_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group28_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w627, some w721, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w448, some w281, some w1575,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1619, some w1199, some w85, some w142,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w284, some w282, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w6157, some w37,
  none, none, none, none, none, none, none, none, none, some w6962, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, none, some w772, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w5787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11192
]
private def group28_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27793175585, 32373953569, 36946929441,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31763704194,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  0, 2557891361, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740351625
]⟩

private def group28_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563233079, group28_pathWords0, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group28_pathWords0.checked 17901563233079 = true from checked_of_cells (cells := group28_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1443, some w14, some w1972, some w281, some w1575,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, none, none, some w142,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2077, some w1585, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w284, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w2216, some w1195, none, none, none, none, none, none, none, some w200,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group28_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18583488289, 23211909921, 27793175841, 32373953569, 36946929441,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41394907254, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group28_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563233175, group28_pathWords1, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group28_pathWords1.checked 17901563233175 = true from checked_of_cells (cells := group28_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w431, some w721, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, none, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, none, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w1387, some w1199, some w85, some w204,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w343, some w1196, none, none, none, none,
  none, some w87, some w21, some w284, some w1182, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1356, none, none, none, none, none, none, none, some w5838,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w6157, some w37,
  none, none, none, none, none, none, none, none, none, some w6962, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9977, some w149, none, none, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14551, none, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group28_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983196705, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 0, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373949794,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390601812, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40926057285, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1413126177, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736577861, 0, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group28_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563234871, group28_pathWords2, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group28_pathWords2.checked 17901563234871 = true from checked_of_cells (cells := group28_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2803, some w14, some w483, some w2598, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w266, some w343, some w326, none, none, none, none,
  none, some w146, some w21, some w284, some w282, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, some w6846, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group28_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18625370673, 23211909921, 27181750833, 31761930801, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650708, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 1982372401,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group28_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563234967, group28_pathWords3, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group28_pathWords3.checked 17901563234967 = true from checked_of_cells (cells := group28_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w59, some w721, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w448, none, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, some w1550, some w254, some w1199, some w85, some w204,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w7334, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1356, none, none, none, none, none, none, none, some w1355,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w6157, some w37,
  none, none, none, none, none, none, none, none, none, some w6962, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, none, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group28_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983327265, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27793175585, 0, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373957954,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 30745966164, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  0, 2557883425, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group28_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563236919, group28_pathWords4, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group28_pathWords4.checked 17901563236919 = true from checked_of_cells (cells := group28_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w797, some w627, some w721, some w485, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w1101, some w8759, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w448, some w12902, none,
  none, some w1275, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1100, none, none, none, none, none, none,
  some w321, none, none, some w7995, none, none, none, none, none, none, none, none,
  none, some w9401, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9977, some w149, some w3513, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14551, some w1139, none, none, some w11224, none, none,
  none, none, none, none, some w4968, none, none, some w17929, none, none, none, none,
  none, none, none, none, none, some w17931
]
private def group28_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434926880545, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 662249698885, 728116573285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27793175585, 31746332705, 0,
  0, 45507560225, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373936710, 0, 0, 45507285830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501985895, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1413126177, 1737073441, 2023371809,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736577861, 2023371333, 0, 0, 2843874117, 0, 0,
  0, 0, 0, 0, 2023371334, 0, 0, 2843874118, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843882599
]⟩

private def group28_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563241015, group28_pathWords5, 2, [0, 4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group28_pathWords5.checked 17901563241015 = true from checked_of_cells (cells := group28_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w790, none, none, none, none, none, some w4, some w211, some w1176,
  some w1101, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w1419, some w10125, some w277, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w7334, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11057,
  some w5768, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483
]
private def group28_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 662249698885, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630216099, 22656747939, 27181681059,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 30745966164, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1178245153, 1446680609, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612
]⟩

private def group28_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563245079, group28_pathWords6, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group28_pathWords6.checked 17901563245079 = true from checked_of_cells (cells := group28_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w627, some w721, some w485, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, some w6208,
  none, some w13488, none, none, none, none, none, none, some w5, some w2263, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, none, some w10238,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w1619, some w1199, some w85, some w204,
  none, none, none, some w1419, some w2209, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w3669, some w5570, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w6157, some w7979,
  none, none, none, none, none, none, none, none, none, some w6962, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w11187, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12665
]
private def group28_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 728034908005, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 0, 36946859633,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 31763704194,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630216099, 23204104611, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 43827753256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2736202838, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739017609
]⟩

private def group28_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563265591, group28_pathWords7, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group28_pathWords7.checked 17901563265591 = true from checked_of_cells (cells := group28_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w11639, some w182, some w59, some w9465, some w10452, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w8026, some w311, some w62, some w790, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w2263, some w2132, some w789,
  none, none, none, none, none, none, none, some w3086, none, some w8757, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, none, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w4802, none,
  none, none, none, some w1419, some w2209, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w7334, some w3844, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w3669, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w1355,
  some w4614, none, none, none, none, none, none, none, none, none, some w1449, some w3413,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group28_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361458447985, 434906896945, 517983327265, 591151841905, 662336448625,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  486012499540, 591147398740, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728035058455, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 0, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40920900930, 0, 0, 0, 0, 18630216099, 23204104611, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 30745966164, 36946997540, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group28_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563269655, group28_pathWords8, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords8.checked 17901563269655 = true from checked_of_cells (cells := group28_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w884, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, some w3717, some w2920, some w667, none, none, none, none, none, some w1800, none, none,
  none, none, none, none, none, none, none, none, some w2908, none, some w11749, some w19980,
  none, none, none, none, none, none, none, some w2914, none, some w13487, none, none,
  none, none, none, none, none, none, some w2921, none, none, none, none, none,
  none, none, none, none, none, some w2924, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, none, some w448, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, none, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3416, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14774
]
private def group28_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690801745, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 591152959780, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983183190, 0, 662302697590, 728117813590, 0, 0, 0,
  0, 0, 0, 0, 591149536615, 0, 728034907495, 0, 0,
  0, 0, 0, 0, 0, 0, 662299563640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701188368265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 0, 27793175585, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2742559062
]⟩

private def group28_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298423, group28_pathWords9, 2, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group28_pathWords9.checked 17901563298423 = true from checked_of_cells (cells := group28_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w448, some w1644, some w1586,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, some w1619, some w246, some w85, some w204,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w8507, some w1388, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24842, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17809
]
private def group28_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175585, 32373949729, 36947060001,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 31763704194,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31761930804, 36947060004, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587321636, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742440585
]⟩

private def group28_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298487, group28_pathWords10, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group28_pathWords10.checked 17901563298487 = true from checked_of_cells (cells := group28_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, some w107, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  some w3707, some w3717, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w483, some w2598, some w1586,
  some w418, some w41, none, none, some w436, some w51, some w15, some w3274, some w1413, some w3670, some w4613, some w1132,
  none, none, none, some w522, none, none, some w2255, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w6921, some w1388, some w6949, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w479, some w23, some w13141, some w3416, none, none, none, none, none, none, none, some w662,
  some w35, some w15480, none, none, none, none, none, none, none, none, some w13139, some w37,
  none, none, none, none, none, none, none, none, none, some w11584, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, some w2431, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12615, some w14774, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6866
]
private def group28_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  508168935460, 591152959780, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27181750833, 31761930801, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937474,
  36947059986, 41390794626, 45507563826, 0, 0, 0, 17807411619, 0, 0,
  31760484771, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937444, 36947060004, 41397145892, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41397264726, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45502189879, 0,
  0, 0, 0, 0, 0, 0, 0, 41397145896, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879043721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 2557890852, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557682006, 2742559062, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736079497
]⟩

private def group28_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298519, group28_pathWords11, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group28_pathWords11.checked 17901563298519 = true from checked_of_cells (cells := group28_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w281, none,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1619, some w246, some w85, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3513, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7785, none, none, some w3815, none, none, none, none,
  none, none, none, none, none, some w12723
]
private def group28_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32373953569, 0,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31763704194,
  36947060034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023371809,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015442006, 0, 0, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843886903
]⟩

private def group28_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298615, group28_pathWords12, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group28_pathWords12.checked 17901563298615 = true from checked_of_cells (cells := group28_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w281, some w1586,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2077, some w1388, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group28_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 32373953569, 36947060001,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36947060004, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group28_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298711, group28_pathWords13, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group28_pathWords13.checked 17901563298711 = true from checked_of_cells (cells := group28_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w705, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, none, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w1387, some w246, some w85, some w204,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w1196, none, none, none, none,
  none, some w87, some w21, some w1447, some w1182, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w11612, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group28_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 0, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373949794,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926057285, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502321719, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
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

private def group28_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563300407, group28_pathWords14, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group28_pathWords14.checked 17901563300407 = true from checked_of_cells (cells := group28_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, some w143, some w107, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, some w3717, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, some w3090, some w8760,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w14869, none, some w2803, some w14, some w483, some w1690, none,
  some w418, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w3670, some w4613, some w1132,
  none, none, none, none, some w2073, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w4163, some w6949, some w1131, none, none, none, none,
  none, some w400, some w9250, some w9326, some w282, some w2304, none, none, none, none, none, none,
  some w479, some w3995, some w15295, some w3416, none, none, none, none, none, none, none, some w662,
  some w4815, some w15480, none, none, none, none, none, none, none, none, some w13139, some w4010,
  none, none, none, none, none, none, none, none, none, some w11584, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, some w2431, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17702, some w2874, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6866
]
private def group28_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 591152959780, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 662252562550, 728117629990, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899125841, 0, 18625370673, 23211909921, 27181750833, 32373941329, 0,
  41397146657, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36947059986, 41390794626, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946662948, 41397145892, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31717958421, 36947059221, 41390606181, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 40922862630, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390785127, 45502189879, 0,
  0, 0, 0, 0, 0, 0, 0, 41397145896, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879043721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 2557890852, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586924070, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736079497
]⟩

private def group28_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563300439, group28_pathWords15, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group28_pathWords15.checked 17901563300439 = true from checked_of_cells (cells := group28_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w448, none, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, none, some w254, some w246, some w85, some w204,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1921, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  none, none, none, none, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group28_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27793175585, 0, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40837019220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 0, 0, 0,
  0, 2557883425, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group28_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563302455, group28_pathWords16, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group28_pathWords16.checked 17901563302455 = true from checked_of_cells (cells := group28_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w483, some w1673, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, some w472, none, none, none, some w642,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group28_pathWords17 : PathTable 10 := ⟨#[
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
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181750833, 32373957921, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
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

private def group28_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563302551, group28_pathWords17, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords17.checked 17901563302551 = true from checked_of_cells (cells := group28_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w705, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, none, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w165, none, none, none, none,
  none, some w87, some w21, some w1447, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  some w5768, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group28_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 0, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 1446680609, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group28_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563304471, group28_pathWords18, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group28_pathWords18.checked 17901563304471 = true from checked_of_cells (cells := group28_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w627, some w107, some w485, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w6595, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, none, none, none,
  some w80, some w1275, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w1921, some w2399, none, none, none, none,
  none, none, none, none, some w9337, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w23708, none, none, none, some w4122, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12495, none, none, none, some w9144, some w642,
  none, none, none, none, none, none, none, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17808
]
private def group28_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 0, 0, 0,
  40926266145, 45507560225, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 0, 0, 0, 40837019205, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1447262241, 0, 0,
  0, 2557887265, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713396, 0, 0, 0, 2552460884, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742436489
]⟩

private def group28_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563306551, group28_pathWords19, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group28_pathWords19.checked 17901563306551 = true from checked_of_cells (cells := group28_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w143, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, some w62, some w1191, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w6595, none, none, none, none, none, none, some w1454, none, none, some w7024,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w522, some w5241, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1921, some w2993, none, none, none, none,
  none, some w146, some w21, some w10245, some w9337, some w189, none, none, none, none, none, none,
  some w321, some w2759, some w9341, some w1487, none, none, none, none, none, none, none, some w376,
  some w2896, none, none, none, none, none, none, none, none, none, some w1376, some w3292,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5766, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3137
]
private def group28_pathWords20 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 728117617990, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 17807411619, 22085601699, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40837019220, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059749, 40837019205, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 40922850630, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069681, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209445
]⟩

private def group28_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563306647, group28_pathWords20, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group28_pathWords20.checked 17901563306647 = true from checked_of_cells (cells := group28_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w705, none, none, none, none, none, some w4, some w1244, none,
  some w1101, some w7514, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, none, some w319, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w11480, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5766, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group28_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 662249698885, 728117618245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40922850885, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069681, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group28_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563308567, group28_pathWords21, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group28_pathWords21.checked 17901563308567 = true from checked_of_cells (cells := group28_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w2211, some w188,
  some w1483, some w41, none, none, some w17, some w359, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, none, none, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w1921, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  some w23666, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group28_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 32373957665, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40837019220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 1415804961, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group28_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563310615, group28_pathWords22, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords22.checked 17901563310615 = true from checked_of_cells (cells := group28_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w8671, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, some w6208,
  none, some w13488, none, none, none, none, none, none, some w5, some w4857, some w2132, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, none, some w10238,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w1619, some w246, some w85, some w204,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w6139, some w5570, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w1376, some w7979,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w11194, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12665
]
private def group28_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434908013425, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 728034908005, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 662254920790, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 0, 36946859633,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31763704194,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 41390932549, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43827753256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2742101078, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739017609
]⟩

private def group28_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563331127, group28_pathWords23, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords23.checked 17901563331127 = true from checked_of_cells (cells := group28_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, some w634, none, some w19818, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w62, some w705, none, none, none, none, none, some w31, some w4638, some w3313,
  none, some w800, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, some w5354, some w19960, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6092, some w2803, some w14, none, none, some w1067,
  some w6146, some w19120, none, none, none, some w51, some w15, some w1224, none, some w1273, some w1091, some w88,
  none, none, none, some w1173, none, some w755, none, none, some w123, some w5872, none, none,
  none, none, some w6101, some w82, some w5538, some w5020, some w1239, some w1451, none, none, none, none,
  none, some w6900, some w86, none, some w5852, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w18851, some w1144, none, none, none, none, none, none, none, none, some w5849, some w4825,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, none, some w1165, some w2874, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group28_pathWords24 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 517983069505, 0, 662356256065,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728037146935, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728796993, 18625370673, 23211909921, 0, 0, 36946732353,
  40922932545, 43880965441, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  36946658658, 41397146642, 45507564562, 0, 0, 0, 17488644515, 0, 27180304803,
  0, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36947059220, 40922850900, 45507552020, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 0, 41397133637, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40842379575, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 2586973270, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group28_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563300367, group28_pathWords24, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group28_pathWords24.checked 17901563300367 = true from checked_of_cells (cells := group28_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w11639, some w8671, some w59, some w107, some w10452, some w1046, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w8026, some w311, some w62, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w4857, some w2132, some w91,
  none, none, none, none, none, none, none, some w3086, none, some w8757, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, none, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, some w4802, some w1695,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3844, some w4002, some w165, none, none, none, none,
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
private def group28_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361458447985, 434908013425, 517983327265, 591152960545, 662336448625,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  486012499540, 591147398740, 662249698900, 728115590740, 0, 0, 0, 0, 0,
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
  27793174820, 0, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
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

private def group28_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563335191, group28_pathWords25, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords25.checked 17901563335191 = true from checked_of_cells (cells := group28_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, none, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w1619, some w246, some w85, some w204,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w2399, none, none, none, none,
  none, some w87, some w21, some w284, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, none, some w193, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5223, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group28_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 0, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 31763704194,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  0, 2557891617, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586998356, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group28_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563363895, group28_pathWords26, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group28_pathWords26.checked 17901563363895 = true from checked_of_cells (cells := group28_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w483, some w2598, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w343, some w2993, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group28_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27181750833, 31761930801, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 41390601812, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 45507351109, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group28_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563363991, group28_pathWords27, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group28_pathWords27.checked 17901563363991 = true from checked_of_cells (cells := group28_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w143, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w1191, none, none, none, none, none, some w4, some w211, some w1176,
  some w1101, some w6595, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w1419, some w10125, some w277, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w2399, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5766, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group28_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630216099, 22656747939, 27181681059,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069681, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group28_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563372055, group28_pathWords28, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group28_pathWords28.checked 17901563372055 = true from checked_of_cells (cells := group28_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, some w627, some w1189, some w485, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w2314, none, none, none, none, none, none, some w5, none, some w260, some w700,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w448, some w281, none,
  some w80, some w1335, none, none, some w17, some w51, some w203, some w692, some w1619, some w2340, some w85, some w1348,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, none, some w162, some w365, none, none, none, none,
  none, some w10147, some w21, some w1066, some w1922, some w1675, none, none, none, none, none, none,
  some w9247, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w115,
  some w35, some w8629, none, none, none, none, none, none, none, none, some w10299, some w37,
  none, none, none, none, none, none, none, none, none, some w11582, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w4754, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9149, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group28_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 508219267105, 591150871585, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728031774565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27793175585, 32373953569, 0,
  40926266145, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 31763704194,
  36946929474, 40926266130, 45507433234, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27718621749, 32373936709, 36946724709, 41390606149, 45507420469, 0, 0, 0,
  0, 0, 0, 31181087574, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986119, 0,
  0, 0, 0, 0, 0, 0, 0, 41395057704, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845632649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557760289, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557748054, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group28_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563429687, group28_pathWords29, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group28_pathWords29.checked 17901563429687 = true from checked_of_cells (cells := group28_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w1189, some w3323, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, some w260, some w700,
  none, none, none, none, none, none, none, some w6, none, some w946, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w202, some w3389, some w281, some w188,
  some w1646, some w1335, none, none, some w17, some w51, some w203, some w692, some w254, some w2340, some w1621, some w1348,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, none, some w162, some w165, none, none, none, none,
  none, some w10147, some w21, some w1066, some w160, some w1675, none, none, none, none, none, none,
  some w9247, some w23, some w1708, some w1923, none, none, none, none, none, none, none, some w115,
  some w10264, some w8629, none, none, none, none, none, none, none, none, some w10299, some w37,
  none, none, none, none, none, none, none, none, none, some w11582, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w4754, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10035, some w6881, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group28_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591150871585, 662336469025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031782215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 22675039009, 26752873505, 32373953569, 36946990113,
  40924177185, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36946929474, 40924177170, 45507433234, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27718621749, 32373936709, 36946724709, 40926122565, 45507420469, 0, 0, 0,
  0, 0, 0, 31181087574, 36946650198, 40923960150, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40837014855, 45501986119, 0,
  0, 0, 0, 0, 0, 0, 0, 41395057704, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845632649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557760289, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group28_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563433751, group28_pathWords30, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group28_pathWords30.checked 17901563433751 = true from checked_of_cells (cells := group28_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w627, none, some w485, some w13, none, none,
  none, some w2, some w1361, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w211, some w127,
  some w1101, some w2314, none, none, none, none, none, none, some w5, none, some w260, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w12902, none,
  some w80, some w1275, none, none, some w17, some w359, some w203, some w2386, some w1619, none, some w85, some w1349,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, some w7404, some w1356, none, none, none, none, none, none, none, some w376,
  some w35, some w9401, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9977, none, none, none, some w4122, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9152, some w11224, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group28_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 662249698885, 728031774565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 31746332705, 0,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 31763704194,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390606150, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45501985895, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1413126177, 0, 0,
  0, 2557887265, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587002693, 2843874117, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group28_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563437623, group28_pathWords31, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group28_pathWords31.checked 17901563437623 = true from checked_of_cells (cells := group28_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, some w627, some w1125, some w485, some w13, none, none,
  none, some w2, none, some w83, none, some w1880, none, some w12, none, none, none, some w1369,
  none, some w6543, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, some w6208,
  none, some w13488, none, none, none, none, none, none, some w5, some w3001, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w448, none, some w10238,
  some w80, some w41, none, none, some w17, some w51, some w203, some w692, some w1619, none, some w85, some w204,
  none, none, none, none, some w10126, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w4164, some w5570, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w140, some w7979,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w5509, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25153
]
private def group28_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 508219267105, 591147587185, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298082011555, 0, 434984094115, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 728034908005, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398230, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27793175585, 0, 36946859633,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 31763704194,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 22667233699, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712389, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43827753256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739344009
]⟩

private def group28_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563462199, group28_pathWords32, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group28_pathWords32.checked 17901563462199 = true from checked_of_cells (cells := group28_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w1125, some w3323, some w208, none, none,
  none, some w2, none, some w83, none, some w13391, none, some w207, none, none, none, some w1369,
  none, some w6543, none, none, none, some w0, none, none, none, none, some w7, none,
  some w8026, some w311, some w62, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w3001, some w2132, some w789,
  none, none, none, none, none, none, none, some w3086, none, some w8757, none, none,
  none, none, none, none, none, none, some w32160, none, none, none, none, none,
  none, none, none, none, none, some w32587, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w202, some w3389, none, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w692, some w254, none, some w1621, some w3692,
  none, none, none, none, some w10126, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3844, some w4002, some w165, none, none, none, none,
  none, some w87, some w21, some w4164, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1923, none, none, none, none, none, none, none, some w115,
  some w4614, some w13240, none, none, none, none, none, none, none, none, some w140, some w29328,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10035, some w14850, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group28_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591147587185, 662336469025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591151843090,
  0, 728118944530, 0, 0, 0, 298082011555, 0, 434984094115, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  486012499540, 591147398740, 662249698900, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398230, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728035058455, 0, 0,
  0, 0, 0, 0, 0, 0, 662336467240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778825865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 22675039009, 26752873505, 0, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  0, 40924177170, 45507434034, 0, 0, 0, 0, 22667233699, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712389, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41396027927, 45502129479, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43861176616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557747510, 2844201526, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741441161
]⟩

private def group28_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563466263, group28_pathWords33, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group28_pathWords33.checked 17901563466263 = true from checked_of_cells (cells := group28_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, some w627, some w721, some w485, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, none, none, none, none, none, none, some w4, none, some w127,
  none, some w2314, none, none, none, none, none, none, some w5, some w905, some w260, some w758,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w448, none, none,
  some w80, some w41, none, none, some w17, some w51, some w203, some w692, some w1619, some w1199, some w85, some w204,
  none, none, none, some w1419, some w2074, some w10139, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w1692, some w1922, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w6157, some w37,
  none, none, none, none, none, none, none, none, none, some w6962, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group28_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728031774565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27793175585, 0, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 31763704194,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630216099, 23207250339, 27186596259,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390606149, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group28_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563494967, group28_pathWords34, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group28_pathWords34.checked 17901563494967 = true from checked_of_cells (cells := group28_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, some w260, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w202, some w1688, some w281, some w8555,
  some w4372, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w2340, none, some w1348,
  none, none, none, some w1419, some w2074, some w10139, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, some w1585, some w162, some w365, none, none, none, none,
  none, some w10147, some w21, some w1692, some w1922, some w1675, none, none, none, none, none, none,
  some w9247, some w23, some w1708, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, some w8629, none, none, none, none, none, none, none, none, some w10299, some w37,
  none, none, none, none, none, none, none, none, none, some w11582, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w9992, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23954, some w5491, none, none, none, none, none, none,
  none, none, none, some w11135
]
private def group28_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 22675039009, 27173422881, 32373953569, 36946921249,
  41395057697, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946929474, 0, 45507433234, 0, 0, 0, 18630216099, 23207250339, 27186596259,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27718621749, 32373936709, 36946650949, 41390606149, 45507420469, 0, 0, 0,
  0, 0, 0, 31181087574, 36946650198, 40923960150, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986119, 0,
  0, 0, 0, 0, 0, 0, 0, 41395057704, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845632649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1948817969,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1921622870, 2269254486, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309182503
]⟩

private def group28_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563495191, group28_pathWords35, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords35.checked 17901563495191 = true from checked_of_cells (cells := group28_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w6565, some w3323, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w790, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, some w905, some w260, none,
  none, none, none, none, none, none, none, some w6, none, some w946, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w202, some w3389, none, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w692, some w254, some w9323, some w1621, some w3692,
  none, none, none, some w1419, some w2074, some w10139, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w7334, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w4611, some w1923, none, none, none, none, none, none, none, some w1355,
  some w10264, some w13240, none, none, none, none, none, none, none, none, some w28778, some w37,
  none, none, none, none, none, none, none, none, none, some w29329, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group28_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591151843105, 662336469025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031782215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 22675039009, 26752873505, 0, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36946990194, 40924177170, 45507434034, 0, 0, 0, 18630216099, 23207250339, 27186596259,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 30745966164, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390601302, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40837014855, 45502129479, 0,
  0, 0, 0, 0, 0, 0, 0, 41396029224, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861176969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group28_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563499031, group28_pathWords36, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group28_pathWords36.checked 17901563499031 = true from checked_of_cells (cells := group28_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, some w127,
  none, some w2314, none, none, none, none, none, none, some w5, none, some w260, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w448, none, none,
  some w80, some w41, none, none, some w17, some w51, some w203, some w692, some w1619, some w246, some w85, some w204,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w87, some w21, some w1066, some w1922, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w9164, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group28_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728031774565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27793175585, 0, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 31763704194,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390606149, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2742559830, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group28_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563560503, group28_pathWords37, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group28_pathWords37.checked 17901563560503 = true from checked_of_cells (cells := group28_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w107, some w3323, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, some w260, some w91,
  none, none, none, none, none, none, none, some w6, none, some w946, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w202, some w3389, none, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w692, some w254, some w246, some w1621, some w3692,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1921, some w165, none, none, none, none,
  none, some w87, some w21, some w1066, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1923, none, none, none, none, none, none, none, some w115,
  some w10264, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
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
private def group28_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591152960545, 662336469025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031782215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 22675039009, 26752873505, 0, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36947060034, 40924177170, 45507434034, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40837019220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40837014855, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group28_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563564567, group28_pathWords38, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group28_pathWords38.checked 17901563564567 = true from checked_of_cells (cells := group28_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w143, some w107, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, some w211, some w127,
  some w1101, some w6595, none, none, none, none, none, none, some w5, none, some w260, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w3978, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w203, some w2386, none, some w246, none, none,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w87, some w21, some w871, some w9337, some w189, none, none, none, none, none, none,
  some w321, some w23, some w7404, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14516, none, some w9992, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group28_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 31745153585, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40837019205, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390606150, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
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

private def group28_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563568663, group28_pathWords39, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group28_pathWords39.checked 17901563568663 = true from checked_of_cells (cells := group28_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w7512,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1644, none,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, some w1619, none, some w85, some w993,
  none, none, none, some w522, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w8507, none, some w1554, some w6970, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w2025, some w1356, none, none, none, none, none, none, none, some w286,
  some w35, some w6185, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5509
]
private def group28_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728031774070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373949729, 0,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 31763704194,
  0, 40926266130, 45507494674, 0, 0, 0, 17807411619, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31761930804, 0, 40926257460, 45507486004, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390606166, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843882582
]⟩

private def group28_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563691703, group28_pathWords40, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords40.checked 17901563691703 = true from checked_of_cells (cells := group28_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, some w627, none, some w32141, some w13, none, none,
  none, some w1797, some w136, some w2032, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, some w211, some w2913,
  some w1101, some w32893, none, none, none, none, none, none, some w5, some w185, some w9484, some w7512,
  none, none, none, none, none, none, none, some w2457, none, some w32892, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w302, none, none,
  some w80, some w973, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, some w2547, some w2126, none, none, none, none, none, none,
  none, none, some w13132, some w11564, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3806, some w149, none, none, some w2738, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14551, none, none, some w7279, some w11224, none, none,
  none, none, none, none, none, none, some w612, some w17929, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group28_pathWords41 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 508219267105, 0, 662304028705,
  728121033505, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 662249698885, 728031774325, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249698630, 728031774070, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 728031774295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27238441761, 0, 0,
  40926266145, 45507494689, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 0, 0, 41392043334, 43774408006, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1468637985, 1737073441, 0,
  0, 2557821729, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736577861, 0, 0, 2586911845, 2843874117, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2843874118, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group28_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563699767, group28_pathWords41, 2, [0, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group28_pathWords41.checked 17901563699767 = true from checked_of_cells (cells := group28_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, some w627, some w721, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w10164, some w5559,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, some w1619, some w1199, some w85, some w993,
  none, none, none, some w1419, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w284, some w282, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1356, none, none, none, none, none, none, none, some w286,
  some w35, some w6185, none, none, none, none, none, none, none, none, some w6157, some w37,
  none, none, none, none, none, none, none, none, none, some w6962, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3513, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7785, none, none, some w2206, none, none, none, none,
  none, none, none, none, none, some w9184
]
private def group28_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31477897249, 36946859809,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 31763704194,
  36946859634, 40926266130, 45507494674, 0, 0, 0, 18630216099, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023371809,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015442006, 0, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843882583
]⟩

private def group28_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563757111, group28_pathWords42, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group28_pathWords42.checked 17901563757111 = true from checked_of_cells (cells := group28_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w1575,
  some w1905, some w141, none, none, some w17, some w273, some w15, some w303, none, none, none, some w142,
  none, none, none, some w1419, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2077, some w1585, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w284, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w1195, none, none, none, none, none, none, none, some w286,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group28_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36946929441,
  41395058721, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 45507564306, 0, 0, 0, 18630216099, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31763109924, 36946929444, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group28_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563757335, group28_pathWords43, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group28_pathWords43.checked 17901563757335 = true from checked_of_cells (cells := group28_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, some w143, none, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w62, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w1101, none, none, none, none, none, none, none, some w5, some w9462, some w9484, none,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, none,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w26226, some w14980, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, some w2126, none, none, none, none, none, none,
  some w321, some w11446, some w15322, some w11564, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w5494, some w5223, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4974, some w24812, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group28_pathWords44 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415430, 662249698630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18881874339, 23458908579, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946736454, 41390601542, 43774408006, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309171028, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165638, 2586998086, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group28_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563765271, group28_pathWords44, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group28_pathWords44.checked 17901563765271 = true from checked_of_cells (cells := group28_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w10164, some w2212,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, some w1619, some w246, some w85, some w993,
  none, none, none, none, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w6185, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w2738, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9144, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25194
]
private def group28_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31477897249, 36947055649,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 31763704194,
  36947060034, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557821729, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2552460884, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742370953
]⟩

private def group28_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563822647, group28_pathWords45, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group28_pathWords45.checked 17901563822647 = true from checked_of_cells (cells := group28_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, some w522, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w1388, some w1921, some w2993, none, none, none, none,
  none, some w146, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group28_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 17807411619, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36947060004, 40837019220, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group28_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563822743, group28_pathWords46, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords46.checked 17901563822743 = true from checked_of_cells (cells := group28_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells47 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2077, none, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3815
]
private def group28_pathWords47 : PathTable 10 := ⟨#[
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
  36947060034, 0, 45507564306, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31763109924, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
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

private def group28_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563822871, group28_pathWords47, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords47.checked 17901563822871 = true from checked_of_cells (cells := group28_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, some w143, some w107, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, some w211, some w2913,
  some w1101, some w6595, none, none, none, none, none, none, some w5, some w185, some w9484, some w32896,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, none, some w14980, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w87, some w21, some w871, some w9337, some w189, none, none, none, none, none, none,
  some w321, some w23, some w28453, some w1487, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w1376, some w6169,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23568,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group28_pathWords48 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249698630, 728031786310, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 23458908579, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40837019205, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40837018950, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1180140081, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group28_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563830807, group28_pathWords48, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group28_pathWords48.checked 17901563830807 = true from checked_of_cells (cells := group28_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, some w1419, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, some w2399, none, none, none, none,
  none, some w87, some w21, some w284, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w14615, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group28_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 18630216099, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2182313556, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group28_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563888151, group28_pathWords49, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group28_pathWords49.checked 17901563888151 = true from checked_of_cells (cells := group28_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, some w627, none, some w485, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, none, some w127,
  none, some w2314, none, none, none, none, none, none, some w5, some w1560, some w260, some w32894,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w10164, none,
  some w80, some w973, none, none, some w17, some w273, some w203, some w303, some w1619, none, some w85, some w993,
  none, none, none, none, some w2074, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w1066, some w1922, some w19277, none, none, none, none, none, none,
  some w96, some w23, some w3288, some w1356, none, none, none, none, none, none, none, some w286,
  some w35, some w6185, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w2738, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w5509, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group28_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728031774565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249698390, 728031774550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 31477897249, 0,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 31763704194,
  0, 40926266130, 45507494674, 0, 0, 0, 0, 23207250339, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390606149, 45502121829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41392043094, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557821729, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group28_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563953719, group28_pathWords50, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group28_pathWords50.checked 17901563953719 = true from checked_of_cells (cells := group28_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w260, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w281, some w9321,
  some w4372, some w1335, none, none, some w17, some w273, some w203, some w303, none, some w2340, none, some w1348,
  none, none, none, none, some w2074, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2077, none, some w162, some w1626, none, none, none, none,
  none, some w10147, some w21, some w1066, some w1922, some w1675, none, none, none, none, none, none,
  some w9247, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w286,
  some w35, some w8629, none, none, none, none, none, none, none, none, some w10299, some w37,
  none, none, none, none, none, none, none, none, none, some w11582, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3815
]
private def group28_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249698390, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 32373953569, 36946932769,
  41395057697, 45507433249, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  36946929474, 0, 45507433234, 0, 0, 0, 0, 23207250339, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31763109924, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27718621749, 32373936709, 36946724709, 41390606149, 45507420469, 0, 0, 0,
  0, 0, 0, 31181087574, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501986119, 0,
  0, 0, 0, 0, 0, 0, 0, 41395057704, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845632649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843874134
]⟩

private def group28_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563953943, group28_pathWords51, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group28_pathWords51.checked 17901563953943 = true from checked_of_cells (cells := group28_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w62, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, some w260, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w4339, none,
  some w79, some w41, none, none, some w17, some w273, some w203, some w303, none, none, none, none,
  none, none, none, some w1419, some w2074, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w1692, some w1922, none, none, none, none, none, none, none,
  some w96, some w23, some w4611, some w3411, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w5494, some w5223, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group28_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 31476718129, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630216099, 23207250339, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390606149, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390601302, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309171028, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group28_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901564019223, group28_pathWords52, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group28_pathWords52.checked 17901564019223 = true from checked_of_cells (cells := group28_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w260, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w4339, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w203, some w303, none, some w246, none, none,
  none, none, none, none, some w2074, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w87, some w21, some w1066, some w1922, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9164
]
private def group28_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249698390, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 31476718129, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 23207250339, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390606149, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2742559830
]⟩

private def group28_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901564084759, group28_pathWords53, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group28_pathWords53.checked 17901564084759 = true from checked_of_cells (cells := group28_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, none, some w600, some w1111, none, some w527, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w6985,
  some w4846, none, some w3006, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w15689, none,
  none, none, none, none, none, none, none, some w39, some w7494, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w2598, none,
  some w8586, some w1037, none, none, some w436, some w51, some w15, some w1618, some w8505, none, some w124, some w88,
  none, none, none, some w4985, none, some w755, some w8506, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w7356, none, some w1116, some w920, none, none, none, none,
  none, some w400, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, some w7957, some w1055, none, none, none, none, none, none, none, some w662,
  some w15335, some w2605, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850, none, some w17709, none, none, none, none, none,
  none, none, none, none, some w6071
]
private def group28_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508217039410, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690801940,
  508190892820, 0, 662272697620, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662269335670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272296295, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 31761930801, 0,
  41392043601, 45507564081, 0, 0, 15729124626, 18630613554, 23211909906, 27180702258, 31760882226,
  0, 40926265650, 45507564562, 0, 0, 0, 17538976163, 0, 27180304803,
  31761467811, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941524, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41392018518, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41392018791, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094, 0, 2587001174, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543
]⟩

private def group28_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565264591, group28_pathWords54, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group28_pathWords54.checked 17901565264591 = true from checked_of_cells (cells := group28_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells55 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850, none, some w17709, none, none, none, none, none,
  none, none, none, none, some w6071
]
private def group28_pathWords55 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094, 0, 2587001174, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543
]⟩

private def group28_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565264471, group28_pathWords55, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords55.checked 17901565264471 = true from checked_of_cells (cells := group28_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w8727, none, none, none, none, none, none, some w4, none, none,
  some w9485, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2803, some w14, some w483, some w2598, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w11516, some w2026,
  none, none, none, some w12785, some w319, some w2167, some w8506, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w266, some w9353, some w8600, none, none, none, none,
  none, some w146, some w21, none, some w28723, some w10320, none, none, none, none, none, none,
  some w159, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w200,
  some w13127, some w7992, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6846, none, some w193, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17704, some w12720, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group28_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662255920420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662255919685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18625370673, 23211909921, 27181750833, 31761930801, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390995026, 43780629826, 0, 0, 0, 18624907683, 22588918179, 27181287843,
  31761467811, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650708, 41390994980, 43780629796, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390994981, 43780629061, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390974311, 45501064551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1982372401,
  0, 2557891617, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586935911, 2843816551,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group28_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565266583, group28_pathWords56, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group28_pathWords56.checked 17901565266583 = true from checked_of_cells (cells := group28_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w1396, none, none, none, none, none,
  some w1252, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w598, none, none, none, none, none, none, some w4, some w19534, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6886, some w139, some w14, some w483, none, some w2123,
  some w79, some w41, none, none, some w26095, some w7846, some w15, none, none, some w1693, none, some w2026,
  none, none, none, some w2534, none, some w2167, some w248, none, some w16, some w6967, none, none,
  none, none, some w18187, some w22, some w18415, some w1109, some w5569, some w1506, none, none, none, none,
  none, some w26610, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w28735, some w37,
  none, none, none, none, none, none, none, none, none, some w29228, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w4317, some w8458, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24817, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group28_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  662255920450, 0, 0, 0, 0, 0, 361337686435, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 507218899525, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728788833, 18630613553, 23211909921, 27181750833, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15728731458, 18624322098, 23211909906, 0, 0,
  36946666818, 0, 43780629826, 0, 0, 0, 18623924643, 0, 27181287843,
  31763630499, 0, 40926265875, 45502191123, 0, 0, 0, 0, 23111246628,
  27793174820, 31701181220, 36946712148, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 26182562373, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793080713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874757, 2843816517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2587001191, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group28_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565265431, group28_pathWords57, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group28_pathWords57.checked 17901565265431 = true from checked_of_cells (cells := group28_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w2555, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w10378,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w8727, some w8756, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w7492, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w18428, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w11516, some w2026,
  none, none, none, some w522, some w10130, some w2167, some w8506, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w407, some w28721, some w8600, none, none, none, none,
  none, some w146, some w21, some w284, some w7954, some w13239, none, none, none, none, none, none,
  some w159, some w23, some w28722, some w2219, none, none, none, none, none, none, none, some w200,
  some w35, some w7992, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, none, none, none, some w193, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12627, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group28_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508217764225, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298082994595, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 662255920420, 728017040980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662255903830, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 31761607041, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390995026, 43780629826, 0, 0, 0, 17807411619, 23205087651, 27181287843,
  31761467811, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946736724, 41390994004, 43780629796, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390993989, 45501065061, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390994006, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45501064551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 0, 0,
  0, 2557891617, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586937124, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group28_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901561135767, group28_pathWords58, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group28_pathWords58.checked 17901561135767 = true from checked_of_cells (cells := group28_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w2555, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w10378,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w32095, some w8756, none, none, none, none, none, some w4, none, none,
  some w9485, none, none, none, none, none, none, none, some w5, none, some w7492, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, some w4570, none, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, some w2026,
  none, none, none, some w12785, some w10130, some w2167, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w9353, some w13238, none, none, none, none,
  none, some w87, some w21, some w284, some w7954, some w10320, none, none, none, none, none, none,
  some w96, some w23, none, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12627, some w12654,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group28_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508217764225, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298082994595, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662255904340, 728017040980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662255919685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662255903830, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 27181427073, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 43780629826, 0, 0, 0, 18624907683, 23205087651, 27181287843,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390994980, 45501064788, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390993989, 43780629061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586937124, 2736289316, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group28_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901561137687, group28_pathWords59, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group28_pathWords59.checked 17901561137687 = true from checked_of_cells (cells := group28_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, some w107, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, some w11777, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w8727, some w32891, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w11751, some w91,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w11750, none, none, none, none, none,
  none, none, none, none, none, some w13464, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4570, some w18428, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, some w13088, some w2026,
  none, none, none, some w522, none, some w2167, some w8506, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w28448, some w8600, none, none, none, none,
  none, some w146, some w21, none, some w11528, some w189, none, none, none, none, none, none,
  some w159, some w23, some w15342, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w7992, none, none, none, none, none, none, none, none, some w15341, some w13190,
  none, none, none, none, none, none, none, none, none, some w15402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17717, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group28_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 591152960545, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 728017364290, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662255920420, 728017364260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662356173910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064894345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27181427073, 31761607041, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 40822596930, 43780629826, 0, 0, 0, 17807411619, 0, 27181287843,
  31761467811, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40822596900, 43780629796, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41397260869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41397260886, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45501064551, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146136, 43879055896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879047561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587328804, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group28_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901561201303, group28_pathWords60, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group28_pathWords60.checked 17901561201303 = true from checked_of_cells (cells := group28_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w2555, some w107, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, some w11777, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w32177, some w705, none, none, none, none, none, some w4, none, none,
  some w9485, some w32890, none, none, none, none, none, none, some w5, none, some w11751, some w91,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w11750, none, none, none, none, none,
  none, none, none, none, none, some w13464, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, none, none,
  some w418, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w9353, some w29909, none, none, none, none,
  none, none, none, none, some w11528, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23528,
  some w1410, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7775, none, none, none, some w17717, some w642,
  none, none, none, none, none, none, none, none, some w2068, some w25201, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25195
]
private def group28_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508217764225, 591152960545, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 728017364290, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662356174420, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662255919685, 728017363525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662356173910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064894345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 0, 0,
  41397146657, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 41390994980, 45501085220, 0, 0, 0, 0,
  0, 0, 0, 0, 41397260869, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164064641, 1450744369, 0, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709796, 0, 0, 0, 2587328804, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2742555205, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742428041
]⟩

private def group28_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901561203223, group28_pathWords61, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords61.checked 17901561203223 = true from checked_of_cells (cells := group28_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, some w15559, some w1528, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w598, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w19793, some w15763,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, none,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, some w18954, some w2026,
  none, none, none, none, none, some w2167, some w18413, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w2986, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, none, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w286,
  some w18953, some w15476, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9123, none, some w612, some w11223, none, none, none, none,
  none, none, none, none, some w3647, some w17927, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group28_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 443793115555, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662255584630, 728017028470, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41390994754, 43780629826, 0, 0, 0, 0, 0, 27181287843,
  31476255139, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390974039, 45501064279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2014520406, 0, 2586911830, 2843812950, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831, 2843812951,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group28_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565788695, group28_pathWords62, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group28_pathWords62.checked 17901565788695 = true from checked_of_cells (cells := group28_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w884, some w431, none, some w38, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, none, some w3884, some w667, none, none, none, none, none, some w1800, none, none,
  none, some w8094, none, none, none, none, none, none, some w5335, none, none, none,
  none, none, none, none, none, none, none, some w5344, none, some w32936, none, none,
  none, none, none, none, none, none, some w5360, none, none, none, none, none,
  none, none, none, none, none, some w5370, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1501, some w14, some w448, some w1690, some w1286,
  some w80, some w283, none, none, some w436, some w51, some w15, none, some w4351, none, some w85, some w1132,
  none, none, none, none, some w2073, none, none, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w4163, some w1225, some w4178, none, none, none, none,
  none, some w400, some w10190, none, some w7408, some w2304, none, none, none, none, none, none,
  some w479, some w11447, none, some w29952, none, none, none, none, none, none, none, some w662,
  some w28474, some w3175, none, none, none, none, none, none, none, none, some w711, some w10329,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group28_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690801745, 517983196705, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 0, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 728120836885, 0, 0, 0, 0,
  0, 0, 517983195430, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591149732455, 0, 728051815015, 0, 0,
  0, 0, 0, 0, 0, 0, 662302697080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701238503305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18162939425, 23211909921, 27793175585, 32373941329, 36946859553,
  40926266145, 43896951841, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  0, 40926266130, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946662948, 40926253860, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373948949, 0, 41398264341, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946858278, 0, 45503238438, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40857047655, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43827406456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group28_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567363703, group28_pathWords63, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group28_pathWords63.checked 17901567363703 = true from checked_of_cells (cells := group28_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch43 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group28_seed0, group28_seed1, group28_seed2, group28_seed3, group28_seed4, group28_seed5, group28_seed6, group28_seed7, group28_seed8, group28_seed9, group28_seed10, group28_seed11, group28_seed12, group28_seed13, group28_seed14, group28_seed15, group28_seed16, group28_seed17, group28_seed18, group28_seed19, group28_seed20, group28_seed21, group28_seed22, group28_seed23, group28_seed24, group28_seed25, group28_seed26, group28_seed27, group28_seed28, group28_seed29, group28_seed30, group28_seed31, group28_seed32, group28_seed33, group28_seed34, group28_seed35, group28_seed36, group28_seed37, group28_seed38, group28_seed39, group28_seed40, group28_seed41, group28_seed42, group28_seed43, group28_seed44, group28_seed45, group28_seed46, group28_seed47, group28_seed48, group28_seed49, group28_seed50, group28_seed51, group28_seed52, group28_seed53, group28_seed54, group28_seed55, group28_seed56, group28_seed57, group28_seed58, group28_seed59, group28_seed60, group28_seed61, group28_seed62, group28_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
