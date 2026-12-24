module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.EightEdgeEars.Part04
import all RamseyC11.EightEdgeEars.Part05

import all RamseyC11.EightEdgeEars.Part06Segment001
import all RamseyC11.EightEdgeEars.Part06Segment002
import all RamseyC11.EightEdgeEars.Part06Segment003
import all RamseyC11.EightEdgeEars.Part06Segment004
import all RamseyC11.EightEdgeEars.Part06Segment005


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group11_pathCells0 : List (Option (WordWitness 11)) := [
  none, some w339, none, some w20, none, none, none, some w3042, none, none, none, none,
  none, some w216, some w19, none, some w3359, none, some w3243, some w6019, some w253, some w1683, none, none,
  none, none, none, some w2859, none, none, some w6789, some w305, some w1613, none, none, none,
  none, some w221, none, none, some w539, some w9851, none, some w5199, none, none, none, none,
  none, some w223, none, none, some w22651, none, some w9942, none, none, none, none, none,
  none, some w224, none, some w5736, some w2792, some w1785, none, none, none, none, none, none,
  none, some w229, some w8318, none, some w3503, none, none, none, none, none, none, none,
  none, some w230, none, some w1417, none, none, none, none, none, none, none, none,
  none, some w238, some w1839, none, none, none, none, none, none, none, none, none,
  none, some w2731, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, none, none, none, some w4906, none, some w10835,
  none, none, none, some w71, some w33, none, none, none, some w371, some w270, some w2640, none,
  none, none, none, some w3457, none, none, none, some w434, some w294, some w2639, none, none,
  none, none, some w637, some w257, none, some w1097, some w21288, none, some w10847, none, none, none,
  none, none, some w735, some w261, some w816, some w5683, some w3228, some w2062, none, none, none, none,
  none, none, some w777, some w271, some w3107, some w3470, some w10817, none, none, none, none, none,
  none, none, some w791, some w278, none, some w1612, none, none, none, none, none, none,
  none, none, some w701, some w262, some w1939, none, none, none, none, none, none, none,
  none, none, some w560, none, none, none, none, none, none, none, none, none,
  none, none, some w2941, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w16039
]
private def group11_pathWords0 : PathTable 11 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0, 0, 0, 0,
  0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610, 664519726098, 728121033010, 801421808658, 0, 0,
  0, 0, 0, 434884807075, 0, 0, 664519726099, 728121032995, 801421808659, 0, 0, 0,
  0, 371390558740, 0, 0, 591146415700, 655958898260, 0, 792860980820, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 664519455045, 0, 801421537605, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 655958873174, 728116696150, 792860955734, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 655958820199, 0, 792860902759, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 799704110712, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 799690549129, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259203642, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0, 41391973697, 0, 49981908289,
  0, 0, 0, 18630613554, 23211909906, 0, 0, 0, 40926265650, 45507564562, 49516200242, 0,
  0, 0, 0, 22567946659, 0, 0, 0, 40926265635, 45507564563, 49516200227, 0, 0,
  0, 0, 23211909908, 27793175060, 0, 36946736724, 41532465940, 0, 50088846100, 0, 0, 0,
  0, 0, 27793174853, 32373940549, 36946650981, 40997429573, 45507293509, 49553809733, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 49511863382, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 0, 49981506919, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 49980659320, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200250, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 3094491461
]⟩

private def group11_seed0 : TriangleEightLiftSeed :=
  {
    report := ⟨22535899695890959, group11_pathWords0, 3, [4, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 19,
    validPaths := (show group11_pathWords0.checked 22535899695890959 = true from checked_of_cells (cells := group11_pathCells0) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells1 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w991, some w497, none, some w9852, some w61, some w3374, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1940, some w30, some w421, none, none, none,
  none, some w45, none, none, some w539, some w7213, some w5459, some w2484, none, none, none, none,
  none, some w40, none, none, some w7703, some w478, some w2957, none, none, none, none, none,
  none, some w42, none, some w1810, none, some w447, none, none, none, none, none, none,
  none, some w43, some w22584, none, some w17096, none, none, none, none, none, none, none,
  none, some w46, none, some w345, none, none, none, none, none, none, none, none,
  none, some w49, some w14412, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, none, none, some w593, some w7609, some w64, some w2416,
  none, none, some w48, some w71, some w33, none, some w680, none, some w7608, none, some w2415, none,
  none, none, none, none, some w848, none, none, some w36, some w102, some w364, none, none,
  none, none, some w95, some w57, none, some w1097, some w8204, some w493, some w3115, none, none, none,
  none, none, some w99, some w54, some w6672, some w486, some w856, some w2578, none, none, none, none,
  none, none, some w101, some w55, some w21287, none, some w14110, none, none, none, none, none,
  none, none, some w5674, some w60, none, some w462, none, none, none, none, none, none,
  none, none, some w5688, some w58, some w14094, none, none, none, none, none, none, none,
  none, none, some w5970, none, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7030, none, none, none, none, none, none,
  some w4220, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10543
]
private def group11_pathWords1 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 0, 655959151649, 728121033265, 792861234209, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 664519726115, 728121033235, 801421808675, 0, 0, 0,
  0, 371390558500, 0, 0, 591146415700, 664519717156, 728116573780, 801421799716, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 664519717445, 728120889925, 801421800005, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 655958811734, 0, 792860894294, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655959151655, 0, 792861234215, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 799688382072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 799775401865, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 0, 36946990113, 41532482337, 45507564577, 50088862497,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954, 0, 41532482322, 0, 50088862482, 0,
  0, 0, 0, 0, 27181681059, 0, 0, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 36946736724, 41532482340, 45507555620, 50088862500, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 49516057157, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41532465462, 0, 50088845622, 0, 0, 0, 0, 0,
  0, 0, 36946990119, 41390589287, 0, 49980523879, 0, 0, 0, 0, 0, 0,
  0, 0, 41396028024, 43774137976, 49985962616, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43861157769, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 0, 0, 0, 0, 0,
  3124122657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 3094753572
]⟩

private def group11_seed1 : TriangleEightLiftSeed :=
  {
    report := ⟨22535899695895063, group11_pathWords1, 3, [0, 3, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 17,
    validPaths := (show group11_pathWords1.checked 22535899695895063 = true from checked_of_cells (cells := group11_pathCells1) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells2 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w22087, some w22117, none, some w924, some w2138, some w61, some w470, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, some w22028, some w22086, none, some w22234, none, some w1940, some w30, some w421, none, none, none,
  none, some w45, none, none, none, some w22501, some w645, some w3949, none, none, none, none,
  none, some w40, none, none, some w22499, none, some w4111, none, none, none, none, none,
  none, some w42, none, some w1810, none, some w447, none, none, none, none, none, none,
  none, some w43, some w2104, none, some w544, none, none, none, none, none, none, none,
  none, some w46, none, some w345, none, none, none, none, none, none, none, none,
  none, some w49, some w444, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w724, some w29, some w20774, some w1438, none, some w108, some w64, some w1179,
  none, none, some w48, some w71, some w33, none, none, none, some w4472, none, some w911, none,
  none, none, some w441, some w20645, some w20773, none, some w922, some w36, some w102, some w364, none, none,
  none, none, some w95, some w57, none, none, none, some w866, none, none, none, none,
  none, none, some w99, some w54, none, some w2317, some w865, some w561, none, none, none, none,
  none, none, some w101, some w55, some w3108, none, some w732, none, none, none, none, none,
  none, none, some w105, some w60, some w21469, some w462, none, none, none, none, none, none,
  none, none, some w106, some w58, some w504, none, none, none, none, none, none, none,
  none, none, some w21468, none, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1178, none, none, none, none,
  some w1735, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1962
]
private def group11_pathWords2 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371392680497, 434909002289, 0, 581519448625, 664519726113, 728121033265, 801421808673, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 298089949475, 371392680467, 0, 508218149795, 0, 664519726115, 728121033235, 801421808675, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 628050392660, 700391650900, 799712769620, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 627395233637, 0, 799688722277, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 655958811734, 0, 792860894294, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655958885735, 0, 792860968295, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 799688382072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 799707326345, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27795296817, 31763634737, 0, 40926265905, 45507564577, 49516200497,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 0, 41532482882, 0, 50088863042, 0,
  0, 0, 18630611475, 23212042531, 27795296787, 0, 36344965539, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 40997425733, 43774478181, 49553805893, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40997430358, 0, 49553810518, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 46046266727, 49980523879, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 49981707896, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 46044435497, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0, 0, 0, 0,
  3094762529, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3123782742
]⟩

private def group11_seed2 : TriangleEightLiftSeed :=
  {
    report := ⟨22535900232696343, group11_pathWords2, 3, [0, 5, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 17,
    validPaths := (show group11_pathWords2.checked 22535900232696343 = true from checked_of_cells (cells := group11_pathCells2) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells3 : List (Option (WordWitness 11)) := [
  none, some w304, some w346, some w20, some w670, none, none, none, some w22654, some w164, some w14420, none,
  none, none, some w19, some w669, none, none, none, some w22653, some w163, some w14419, none, none,
  none, some w190, some w3117, none, none, none, none, none, none, none, none, none,
  none, some w334, none, none, none, none, none, none, none, none, none, none,
  none, some w323, some w4091, none, some w22580, none, some w23122, none, none, none, none, none,
  none, some w327, none, some w6349, none, some w2279, none, none, none, none, none, none,
  none, some w332, some w22581, none, some w17095, none, none, none, none, none, none, none,
  none, some w335, none, some w2653, none, none, none, none, none, none, none, none,
  none, some w341, some w17116, none, none, none, none, none, none, none, none, none,
  none, some w2107, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w577, some w394, none, some w6687, none, some w2371, none, none, none, none,
  none, none, some w4236, none, some w21216, none, some w16645, none, none, none, none, none,
  none, none, none, some w21219, none, some w16647, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w16671, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2625, some w8769, none, some w20132, none, some w6618, none, none, none,
  none, none, none, some w33296, none, some w33555, none, some w34749, none, none, none, none,
  none, none, none, none, some w33560, none, some w34837, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w34865
]
private def group11_pathWords3 : PathTable 11 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 0, 0, 664519721761, 728121033505, 801421804321, 0,
  0, 0, 298089816850, 362514326290, 0, 0, 0, 664519721746, 728121033490, 801421804306, 0, 0,
  0, 298089816595, 362514326035, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 371390554420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690731845, 517981942885, 0, 655957767269, 0, 792859849829, 0, 0, 0, 0, 0,
  0, 517981942870, 0, 655957767254, 0, 792859849814, 0, 0, 0, 0, 0, 0,
  0, 591129691495, 655957767271, 0, 792859849831, 0, 0, 0, 0, 0, 0, 0,
  0, 661982041720, 0, 799420995192, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696108017545, 799420999561, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259211562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 27793171269, 32373871429, 0, 40997360453, 0, 49553740613, 0, 0, 0, 0,
  0, 0, 32373871430, 0, 40997360454, 0, 49553740614, 0, 0, 0, 0, 0,
  0, 0, 0, 40997368935, 0, 49553749095, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 49965983625, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1737073477, 2023367493, 0, 2562335557, 0, 3097109317, 0, 0, 0,
  0, 0, 0, 2023367494, 0, 2562335558, 0, 3097109318, 0, 0, 0, 0,
  0, 0, 0, 0, 2585867367, 0, 3122738279, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 3123996553
]⟩

private def group11_seed3 : TriangleEightLiftSeed :=
  {
    report := ⟨22536037134787111, group11_pathWords3, 2, [4, 5, 6, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 16,
    validPaths := (show group11_pathWords3.checked 22536037134787111 = true from checked_of_cells (cells := group11_pathCells3) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells4 : List (Option (WordWitness 11)) := [
  none, some w304, some w346, some w1247, none, some w22209, some w22328, none, some w22508, some w164, some w17091, none,
  none, none, none, none, some w22210, some w22327, none, some w5182, some w163, some w1723, none, none,
  none, some w190, none, none, some w22246, none, some w22507, none, some w11008, none, none, none,
  none, some w334, some w22146, some w22247, some w4093, some w22509, none, some w14395, none, none, none, none,
  none, some w323, none, none, none, none, none, none, none, none, none, none,
  none, some w327, none, some w6349, some w4288, some w2279, none, none, none, none, none, none,
  none, some w332, some w7700, none, some w2795, none, none, none, none, none, none, none,
  none, some w335, none, some w2653, none, none, none, none, none, none, none, none,
  none, some w341, some w3050, none, none, none, none, none, none, none, none, none,
  none, some w2107, none, none, none, none, none, none, none, none, none, none,
  none, none, some w20529, some w20534, some w442, some w1885, some w2410, some w20830, some w21121, some w171, some w21472, some w1416,
  none, none, some w420, none, none, some w2409, some w20939, some w21120, some w177, some w21471, some w1535, none,
  none, none, some w20591, some w217, some w20722, some w20831, some w3105, some w21141, none, some w14069, none, none,
  none, none, some w20666, some w393, some w4453, some w5670, none, none, none, none, none, none,
  none, none, some w577, some w394, none, some w6687, none, some w2371, none, none, none, none,
  none, none, some w606, some w412, some w8873, some w6698, some w3028, none, none, none, none, none,
  none, none, some w620, some w391, some w5692, some w3236, none, none, none, none, none, none,
  none, none, some w586, some w361, some w3237, none, none, none, none, none, none, none,
  none, none, some w610, none, none, none, none, none, none, none, none, none,
  none, none, some w9787, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w13650
]
private def group11_pathWords4 : PathTable 11 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444724761649, 518526419745, 0, 641687331377, 728121033505, 792259568177, 0,
  0, 0, 0, 0, 444724761650, 518526419730, 0, 664519726130, 728121033490, 801421808690, 0, 0,
  0, 298089816595, 0, 0, 508308464147, 0, 641687331347, 0, 792259568147, 0, 0, 0,
  0, 371390554420, 436354031924, 508308464180, 581525184820, 641687331380, 0, 792259568180, 0, 0, 0, 0,
  0, 444690731845, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 517981942870, 0, 655957767254, 696108030070, 792859849814, 0, 0, 0, 0, 0, 0,
  0, 591129691495, 655957902695, 0, 792859985255, 0, 0, 0, 0, 0, 0, 0,
  0, 661982041720, 0, 799420995192, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696108017545, 799455668105, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259211562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11467838513, 14052538913, 18630613537, 23211909681, 27792851745, 31769279009, 37490082593, 40926266145, 46046462753, 49516200737,
  0, 0, 14049315234, 0, 0, 27792851730, 32407901234, 37490082578, 40926266130, 46046462738, 49516200722, 0,
  0, 0, 18682192403, 23211909651, 27272126995, 31769279011, 36345324051, 40105458211, 0, 49516223011, 0, 0,
  0, 0, 24037171508, 27793170740, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 0, 27793171269, 32373871429, 0, 40997360453, 0, 49553740613, 0, 0, 0, 0,
  0, 0, 32373879894, 36945605718, 40997368918, 43541436534, 49553749078, 0, 0, 0, 0, 0,
  0, 0, 36945741159, 41373877607, 43506751879, 49963812199, 0, 0, 0, 0, 0, 0,
  0, 0, 41376044664, 43506751096, 49965979256, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43541424009, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49548636458, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 3122873703
]⟩

private def group11_seed4 : TriangleEightLiftSeed :=
  {
    report := ⟨22535766551839271, group11_pathWords4, 3, [6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group11_pathWords4.checked 22535766551839271 = true from checked_of_cells (cells := group11_pathCells4) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells5 : List (Option (WordWitness 11)) := [
  none, some w4497, some w32, some w3485, none, some w1041, some w497, none, some w9852, some w61, some w3374, none,
  none, none, some w3484, none, none, none, none, none, none, none, none, none,
  none, none, none, some w648, none, none, some w1940, some w30, some w421, none, none, none,
  none, some w4498, none, some w4501, none, some w22587, none, some w11013, none, none, none, none,
  none, some w40, none, none, some w7703, some w478, some w2957, none, none, none, none, none,
  none, some w4278, none, some w22585, none, some w11011, none, none, none, none, none, none,
  none, some w4503, some w22586, none, some w11012, none, none, none, none, none, none, none,
  none, some w4506, none, some w23182, none, none, none, none, none, none, none, none,
  none, some w4513, some w23183, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5393, some w3753, some w1197, some w4457, some w593, some w21223, some w64, some w10825,
  none, none, some w48, some w3748, some w3752, none, some w4456, none, some w21222, none, some w10824, none,
  none, none, none, none, some w1237, some w727, none, some w36, some w102, some w364, none, none,
  none, none, some w4676, some w57, some w5125, some w4899, some w21224, some w493, some w10826, none, none, none,
  none, none, some w99, some w54, none, some w486, some w856, some w2578, none, none, none, none,
  none, none, some w5667, some w4691, some w21221, none, some w10823, none, none, none, none, none,
  none, none, some w5675, some w4470, none, some w21978, none, none, none, none, none, none,
  none, none, some w5689, some w4476, some w21979, none, none, none, none, none, none, none,
  none, none, some w5971, none, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w15823, none, none, none, some w34882, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w20501
]
private def group11_pathWords5 : PathTable 11 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 0, 655959151649, 728121033265, 792861234209, 0,
  0, 0, 299196965650, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 444690940435, 0, 0, 664519726115, 728121033235, 801421808675, 0, 0, 0,
  0, 389104939300, 0, 517985415460, 0, 655961239844, 0, 792863322404, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 664519717445, 728120889925, 801421800005, 0, 0, 0, 0, 0,
  0, 517985280310, 0, 655961104694, 0, 792863187254, 0, 0, 0, 0, 0, 0,
  0, 591183090535, 655961105255, 0, 792863187815, 0, 0, 0, 0, 0, 0, 0,
  0, 662836426360, 0, 800275379832, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 709778171785, 800275523465, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810353, 24319058721, 27793183777, 32374088481, 36946990113, 40997577505, 45507564577, 49553957665,
  0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466, 0, 40997577490, 0, 49553957650, 0,
  0, 0, 0, 0, 27793183779, 32374080019, 0, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 24319058724, 27793174820, 32374088484, 36949078308, 40997577508, 45507555620, 49553957668, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 49516057157, 0, 0, 0, 0,
  0, 0, 32374080054, 36948943158, 40997569078, 0, 49553949238, 0, 0, 0, 0, 0,
  0, 0, 36948943719, 41427276647, 0, 50017211239, 0, 0, 0, 0, 0, 0,
  0, 0, 41427285624, 44361135736, 50017220216, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 44361279369, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1985622308, 0, 0, 0, 3126210852, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 3126076263
]⟩

private def group11_seed5 : TriangleEightLiftSeed :=
  {
    report := ⟨22536999207457303, group11_pathWords5, 3, [3, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 31,
    validPaths := (show group11_pathWords5.checked 22536999207457303 = true from checked_of_cells (cells := group11_pathCells5) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells6 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w22207, some w22249, none, some w22511, some w61, some w3947, none,
  none, none, some w19, none, none, some w22248, none, some w22510, none, some w3946, none, none,
  none, none, none, some w22208, some w22326, none, some w1940, some w30, some w421, none, none, none,
  none, some w45, some w22147, some w22250, some w912, some w22512, none, some w7244, none, none, none, none,
  none, some w40, none, none, none, none, none, none, none, none, none, none,
  none, some w42, none, some w1810, some w1065, some w447, none, none, none, none, none, none,
  none, some w43, some w2104, none, some w544, none, none, none, none, none, none, none,
  none, some w46, none, some w345, none, none, none, none, none, none, none, none,
  none, some w49, some w444, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, some w20520, some w20551, some w20593, some w29, some w20724, some w20937, some w827, some w108, some w64, some w1179,
  none, none, some w48, some w20592, some w33, some w20723, some w20832, some w836, some w21142, none, some w9784, none,
  none, none, none, none, some w854, some w20938, some w21119, some w36, some w21470, some w364, none, none,
  none, none, some w20667, some w57, some w1060, some w1564, none, none, none, none, none, none,
  none, none, some w99, some w54, none, some w2317, none, some w561, none, none, none, none,
  none, none, some w101, some w55, some w3108, some w1638, some w732, none, none, none, none, none,
  none, none, some w105, some w60, some w1428, some w462, none, none, none, none, none, none,
  none, none, some w106, some w58, some w504, none, none, none, none, none, none, none,
  none, none, some w98, none, none, none, none, none, none, none, none, none,
  none, none, some w4267, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2711
]
private def group11_pathWords6 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444724761633, 508308464417, 0, 641687331617, 728121033265, 792259568417, 0,
  0, 0, 298089816850, 0, 0, 508308464402, 0, 641687331602, 0, 792259568402, 0, 0,
  0, 0, 0, 444724761635, 518526419475, 0, 664519726115, 728121033235, 801421808675, 0, 0, 0,
  0, 371390558500, 436354036004, 508308464420, 581525188900, 641687331620, 0, 792259568420, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 655958811734, 700386220150, 792860894294, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655958885735, 0, 792860968295, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 799688382072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 799707326345, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757571633, 15762805793, 18682192673, 23211909921, 27272127265, 32407901217, 36345324321, 40926265905, 45507564577, 49516200497,
  0, 0, 15729124674, 18682192658, 23211909906, 27272127250, 31769279026, 36345324306, 40105458226, 0, 49516223026, 0,
  0, 0, 0, 0, 27792851475, 32407901219, 37490082323, 40926265875, 46046462483, 49516200467, 0, 0,
  0, 0, 24037175588, 27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 40997425733, 0, 49553805893, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40997430358, 43793094774, 49553810518, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774138759, 49980523879, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 49981707896, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49548632378, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 3123856743
]⟩

private def group11_seed6 : TriangleEightLiftSeed :=
  {
    report := ⟨22535903990792727, group11_pathWords6, 3, [6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group11_pathWords6.checked 22535903990792727 = true from checked_of_cells (cells := group11_pathCells6) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells7 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w562, some w1461, none, some w6355, some w61, some w2585, none,
  none, none, some w19, none, none, none, none, some w6354, none, some w2584, none, none,
  none, none, none, none, some w1115, none, some w12283, some w30, some w7246, none, none, none,
  none, some w45, none, some w8303, none, some w22588, some w494, some w23135, none, none, none, none,
  none, some w40, none, none, some w1172, none, some w8368, none, none, none, none, none,
  none, some w42, none, some w1810, none, some w447, none, none, none, none, none, none,
  none, some w43, some w2104, none, some w544, none, none, none, none, none, none, none,
  none, some w46, none, some w345, none, none, none, none, none, none, none, none,
  none, some w49, some w444, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, none, some w7577, some w10639, some w21226, some w435, some w21905,
  none, none, some w48, some w71, some w33, some w831, some w7576, none, some w21225, some w438, some w21904, none,
  none, none, none, none, none, some w1889, some w1215, some w36, some w102, some w364, none, none,
  none, none, some w95, some w57, some w9625, some w8179, some w500, some w718, some w3113, none, none, none,
  none, none, some w99, some w54, some w1364, some w2317, none, some w561, none, none, none, none,
  none, none, some w101, some w55, some w3108, none, some w732, none, none, none, none, none,
  none, none, some w105, some w60, none, some w462, none, none, none, none, none, none,
  none, none, some w106, some w58, some w504, none, none, none, none, none, none, none,
  none, none, some w98, none, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2100, none, none, none, some w34886, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9570
]
private def group11_pathWords7 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 0, 664519725857, 728121033265, 801421808417, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 664519725842, 0, 801421808402, 0, 0,
  0, 0, 0, 0, 517986402835, 0, 655962227219, 728121033235, 792864309779, 0, 0, 0,
  0, 371390558500, 0, 517986398500, 0, 655962222884, 728121028900, 792864305444, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 654825427525, 0, 792264380997, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 655958811734, 0, 792860894294, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655958885735, 0, 792860968295, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 799688382072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 799707326345, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 32374149921, 36350153761, 40997638945, 45507564321, 49554019105,
  0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906, 0, 40997638930, 45507564306, 49554019090, 0,
  0, 0, 0, 0, 0, 32374150179, 36950065683, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 23211909924, 27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 49516196132, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36350136901, 40997425733, 0, 49553805893, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40997430358, 0, 49553810518, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 49980523879, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 49981707896, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2023371044, 0, 0, 0, 3127193892, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 3097113959
]⟩

private def group11_seed7 : TriangleEightLiftSeed :=
  {
    report := ⟨22538098719081239, group11_pathWords7, 3, [3, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 31,
    validPaths := (show group11_pathWords7.checked 22538098719081239 = true from checked_of_cells (cells := group11_pathCells7) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells8 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w497, none, some w9852, some w61, some w3374, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1115, none, some w12283, some w30, some w7246, none, none, none,
  none, some w45, none, none, none, some w7213, none, some w2484, none, none, none, none,
  none, some w40, some w6006, none, some w43733, some w478, some w46014, none, none, none, none, none,
  none, some w42, none, some w1810, none, some w447, none, none, none, none, none, none,
  none, some w43, some w2104, none, some w544, none, none, none, none, none, none, none,
  none, some w46, none, some w345, none, none, none, none, none, none, none, none,
  none, some w49, some w444, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, none, some w1439, some w593, some w7609, some w64, some w2416,
  none, none, some w48, some w71, some w33, none, some w680, none, some w7608, none, some w2415, none,
  none, none, none, none, none, some w1889, some w1215, some w36, some w102, some w364, none, none,
  none, none, some w95, some w57, some w5957, none, some w37981, some w493, some w40695, none, none, none,
  none, none, some w99, some w54, some w6278, some w486, some w856, some w2578, none, none, none, none,
  none, none, some w101, some w55, some w3108, none, some w732, none, none, none, none, none,
  none, none, some w105, some w60, none, some w462, none, none, none, none, none, none,
  none, none, some w106, some w58, some w504, none, none, none, none, none, none, none,
  none, none, some w98, none, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10490, none, none, none, some w34885, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2711
]
private def group11_pathWords8 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 655959151649, 728121033265, 792861234209, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 517986402835, 0, 655962227219, 728121033235, 792864309779, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 664519717156, 0, 801421799716, 0, 0, 0, 0,
  0, 444690797125, 517986259525, 0, 655962083909, 728120889925, 792864166469, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 655958811734, 0, 792860894294, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655958885735, 0, 792860968295, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 799688382072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 799707326345, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 32374150177, 36946990113, 41532482337, 45507564577, 50088862497,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954, 0, 41532482322, 0, 50088862482, 0,
  0, 0, 0, 0, 0, 32374150179, 36950065683, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 23211909924, 27793174820, 32374141220, 0, 40997630244, 45507555620, 49554010404, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 49516057157, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40997430358, 0, 49553810518, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 49980523879, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 49981707896, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1990398533, 0, 0, 0, 3127054917, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 3123856743
]⟩

private def group11_seed8 : TriangleEightLiftSeed :=
  {
    report := ⟨22538098719085079, group11_pathWords8, 3, [4, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 31,
    validPaths := (show group11_pathWords8.checked 22538098719085079 = true from checked_of_cells (cells := group11_pathCells8) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells9 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w497, some w1127, some w6014, some w61, some w17093, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w803, some w1940, some w30, some w421, none, none, none,
  none, some w45, none, none, none, some w7213, none, some w2484, none, none, none, none,
  none, some w40, none, some w6012, some w7703, some w478, some w2957, none, none, none, none, none,
  none, some w42, none, some w925, none, some w3253, none, none, none, none, none, none,
  none, some w43, some w2104, none, some w544, none, none, none, none, none, none, none,
  none, some w46, none, some w345, none, none, none, none, none, none, none, none,
  none, some w49, some w444, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, none, none, some w6666, some w7609, some w64, some w2416,
  none, none, some w48, some w71, some w33, none, some w680, none, some w7608, none, some w2415, none,
  none, none, none, none, none, none, some w1257, some w36, some w102, some w364, none, none,
  none, none, some w95, some w57, none, some w6676, some w8204, some w493, some w3115, none, none, none,
  none, none, some w99, some w54, some w7105, some w486, some w856, some w2578, none, none, none, none,
  none, none, some w101, some w948, some w1382, none, some w3919, none, none, none, none, none,
  none, none, some w105, some w60, none, some w462, none, none, none, none, none, none,
  none, none, some w106, some w58, some w504, none, none, none, none, none, none, none,
  none, none, some w98, none, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7032, none, none, none, none, some w8805, none, none, none,
  none, none, none, none, none, none, none, some w1962
]
private def group11_pathWords9 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591218950705, 654885409825, 728121033265, 792324363297, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 591218950675, 664519726115, 728121033235, 801421808675, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 664519717156, 0, 801421799716, 0, 0, 0, 0,
  0, 444690797125, 0, 591218807365, 664519717445, 728120889925, 801421800005, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 654885069910, 0, 792324023382, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655958885735, 0, 792860968295, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 799688382072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 799707326345, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 0, 36410119201, 41532482337, 45507564577, 50088862497,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954, 0, 41532482322, 0, 50088862482, 0,
  0, 0, 0, 0, 0, 0, 36951184419, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 36951175460, 41532482340, 45507555620, 50088862500, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36951175749, 40926122565, 45507555909, 49516057157, 0, 0, 0, 0,
  0, 0, 32373941334, 36409779286, 40930321494, 0, 49520256086, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 49980523879, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 49981707896, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1738740293, 0, 0, 0, 0, 3094753861, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3123782742
]⟩

private def group11_seed9 : TriangleEightLiftSeed :=
  {
    report := ⟨22540297742340631, group11_pathWords9, 3, [4, 5, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 22,
    validPaths := (show group11_pathWords9.checked 22540297742340631 = true from checked_of_cells (cells := group11_pathCells9) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells10 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, some w558, some w2138, some w61, some w470, none,
  none, none, some w19, none, none, none, none, some w9853, none, some w4527, none, none,
  none, none, none, none, none, some w803, some w1940, some w30, some w421, none, none, none,
  none, some w45, none, none, none, none, none, none, none, none, none, none,
  none, some w40, none, none, some w7212, none, some w2797, none, none, none, none, none,
  none, some w42, some w6782, some w925, some w511, some w3253, none, none, none, none, none, none,
  none, some w43, some w2104, none, some w544, none, none, none, none, none, none, none,
  none, some w46, none, some w345, none, none, none, none, none, none, none, none,
  none, some w49, some w444, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, none, none, some w1365, some w811, some w64, some w2724,
  none, none, some w48, some w71, some w33, none, none, some w673, some w4472, none, some w911, none,
  none, none, none, none, none, none, some w1257, some w36, some w102, some w364, none, none,
  none, none, some w95, some w57, none, none, some w8203, none, some w2943, none, none, none,
  none, none, some w99, some w54, some w6675, some w1155, some w590, some w3918, none, none, none, none,
  none, none, some w101, some w948, some w557, some w842, some w3235, none, none, none, none, none,
  none, none, some w105, some w60, none, some w462, none, none, none, none, none, none,
  none, none, some w106, some w58, some w504, none, none, none, none, none, none, none,
  none, none, some w98, none, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7032, none, none, none, none, some w7053, none, none, none,
  none, none, none, none, none, none, none, some w1962
]
private def group11_pathWords10 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 664519726113, 728121033265, 801421808673, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 655959221570, 0, 792861304130, 0, 0,
  0, 0, 0, 0, 0, 591218950675, 664519726115, 728121033235, 801421808675, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 664519512645, 0, 801421595205, 0, 0, 0, 0, 0,
  0, 517982987350, 591215535190, 654885069910, 728117617750, 792324023382, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655958885735, 0, 792860968295, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 799688382072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 799707326345, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 0, 36951184417, 41397146657, 45507564577, 49987081249,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 36947060034, 41532482882, 0, 50088863042, 0,
  0, 0, 0, 0, 0, 0, 36951184419, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 41532469540, 0, 50088849700, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 49520251461, 0, 0, 0, 0,
  0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 49512784982, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 49980523879, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 49981707896, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1738740293, 0, 0, 0, 0, 3094549061, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3123782742
]⟩

private def group11_seed10 : TriangleEightLiftSeed :=
  {
    report := ⟨22540297742467607, group11_pathWords10, 3, [4, 5, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group11_pathWords10.checked 22540297742467607 = true from checked_of_cells (cells := group11_pathCells10) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells11 : List (Option (WordWitness 11)) := [
  none, some w339, none, some w20, none, none, none, none, none, none, none, none,
  none, some w216, some w19, some w8989, some w7673, none, some w12249, some w6019, some w253, some w1683, none, none,
  none, some w8980, some w8988, none, some w8299, none, some w6789, some w305, some w1613, none, none, none,
  none, some w221, none, none, none, some w7701, some w7707, some w300, none, none, none, none,
  none, some w223, none, none, some w6352, none, some w356, none, none, none, none, none,
  none, some w224, none, some w5736, none, some w1785, none, none, none, none, none, none,
  none, some w229, some w8318, none, some w3503, none, none, none, none, none, none, none,
  none, some w230, none, some w1417, none, none, none, none, none, none, none, none,
  none, some w238, some w1839, none, none, none, none, none, none, none, none, none,
  none, some w2731, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, none, none, none, some w9670, none, some w3784,
  none, none, none, some w7547, some w33, some w8839, some w9611, none, some w371, some w270, some w2640, none,
  none, none, some w7546, some w8824, some w8838, none, some w13770, some w434, some w294, some w2639, none, none,
  none, none, some w637, some w257, none, none, none, some w8890, none, none, none, none,
  none, none, some w735, some w261, none, some w5683, some w8891, some w2062, none, none, none, none,
  none, none, some w777, some w271, some w10686, none, some w5997, none, none, none, none, none,
  none, none, some w791, some w278, some w8899, some w1612, none, none, none, none, none, none,
  none, none, some w701, some w262, some w1939, none, none, none, none, none, none, none,
  none, none, some w560, none, none, none, none, none, none, none, none, none,
  none, none, some w2941, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2708, none, none, none, none, some w8806,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7539
]
private def group11_pathWords11 : PathTable 11 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 251665994770, 298089816850, 371390591282, 434894314034, 0, 581519391282, 664519726098, 728121033010, 801421808658, 0, 0,
  0, 298089818899, 371390591267, 0, 508217231779, 0, 664519726099, 728121032995, 801421808659, 0, 0, 0,
  0, 371390558740, 0, 0, 0, 662259136084, 700645406292, 761192281684, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 662265628517, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 655958873174, 0, 792860955734, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 655958820199, 0, 792860902759, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 799704110712, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 799690549129, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259203642, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0, 41532482881, 0, 50088863041,
  0, 0, 0, 18630619442, 23211909906, 27793207602, 31763577394, 0, 40926265650, 45507564562, 49516200242, 0,
  0, 0, 18630619427, 23211911955, 27793207587, 0, 36344961955, 40926265635, 45507564563, 49516200227, 0, 0,
  0, 0, 23211909908, 27793175060, 0, 0, 0, 43783845460, 0, 0, 0, 0,
  0, 0, 27793174853, 32373940549, 0, 40997429573, 43790337893, 49553809733, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 40997426262, 0, 49553806422, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 45511427431, 49981506919, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 49980659320, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200250, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1737073426, 0, 0, 0, 0, 3094762514,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3123844182
]⟩

private def group11_seed11 : TriangleEightLiftSeed :=
  {
    report := ⟨22571084067914255, group11_pathWords11, 3, [1, 5, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 17,
    validPaths := (show group11_pathWords11.checked 22571084067914255 = true from checked_of_cells (cells := group11_pathCells11) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells12 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w3032, some w3922, none, some w3927, some w2138, some w61, some w470, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, some w3031, some w2643, none, some w3618, none, some w1940, some w30, some w421, none, none, none,
  none, some w45, none, none, none, some w3368, some w3247, some w654, none, none, none, none,
  none, some w40, none, none, some w3122, none, some w696, none, none, none, none, none,
  none, some w42, none, some w1810, none, some w447, none, none, none, none, none, none,
  none, some w43, some w2104, none, some w544, none, none, none, none, none, none, none,
  none, some w46, none, some w345, none, none, none, none, none, none, none, none,
  none, some w49, some w444, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4226, some w29, some w3592, some w4058, none, some w108, some w64, some w1179,
  none, none, some w48, some w71, some w33, none, none, none, some w4472, none, some w911, none,
  none, none, some w2850, some w3587, some w3103, none, some w4241, some w36, some w102, some w364, none, none,
  none, none, some w95, some w57, none, none, none, some w3602, none, none, none, none,
  none, none, some w99, some w54, none, some w2317, some w5139, some w561, none, none, none, none,
  none, none, some w101, some w55, some w3108, none, some w732, none, none, none, none, none,
  none, none, some w105, some w60, some w4074, some w462, none, none, none, none, none, none,
  none, none, some w106, some w58, some w504, none, none, none, none, none, none, none,
  none, none, some w98, none, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1178, none, none, none, none,
  some w1735, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1962
]
private def group11_pathWords12 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390591537, 434911091249, 0, 581519456817, 664519726113, 728121033265, 801421808673, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 298089818915, 371390591507, 0, 508218280355, 0, 664519726115, 728121033235, 801421808675, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 662275913300, 700393748052, 765487248980, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 662249899877, 0, 764834056037, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 655958811734, 0, 792860894294, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655958885735, 0, 792860968295, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 799688382072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 799707326345, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630619697, 23211909921, 27793207857, 31763642929, 0, 40926265905, 45507564577, 49516200497,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 0, 41532482882, 0, 50088863042, 0,
  0, 0, 18630619667, 23211911971, 27793207827, 0, 36344966051, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 0, 43800622676, 0, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 40997425733, 43774609253, 49553805893, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40997430358, 0, 49553810518, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 45511492967, 49980523879, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 49981707896, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0, 0, 0, 0,
  3094762529, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3123782742
]⟩

private def group11_seed12 : TriangleEightLiftSeed :=
  {
    report := ⟨22606268440003095, group11_pathWords12, 3, [0, 5, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 17,
    validPaths := (show group11_pathWords12.checked 22606268440003095 = true from checked_of_cells (cells := group11_pathCells12) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells13 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w738, some w562, none, some w924, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, some w552, some w539, none, some w494, some w1669, none, none, none, none,
  none, some w40, none, none, none, none, some w6798, none, none, none, none, none,
  none, some w42, none, none, none, some w7719, none, none, none, none, none, none,
  none, some w43, none, none, some w1536, none, none, none, none, none, none, none,
  none, some w46, none, some w5185, none, none, none, none, none, none, none, none,
  none, some w49, some w7726, none, none, none, none, none, none, none, none, none,
  none, some w4735, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4883, some w29, some w5118, some w706, some w4462, some w108, some w435, none,
  none, none, some w48, some w71, some w33, some w831, none, none, none, some w438, some w2061, none,
  none, none, some w441, some w783, some w848, none, some w922, some w36, some w102, some w4706, none, none,
  none, none, some w95, some w57, some w5408, some w4897, some w500, some w718, some w1783, none, none, none,
  none, none, some w99, some w54, some w816, none, some w3770, some w8229, none, none, none, none,
  none, none, some w4684, some w55, none, some w4072, some w7640, none, none, none, none, none,
  none, none, some w4689, some w60, none, some w6302, none, none, none, none, none, none,
  none, none, some w4693, some w3225, some w6724, none, none, none, none, none, none, none,
  none, none, some w5140, some w13936, none, none, none, none, none, none, none, none,
  none, none, some w16458, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2100, some w9515, none, none, some w10522, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w33421, none, none, some w20273, none, none, none, none, none,
  none, none, none, none, none, some w15945
]
private def group11_pathWords13 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519448625, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 517982987860, 591146415700, 0, 728121028900, 761192281636, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760854649397, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 760872543062, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 761191875943, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760907781752, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761102755721, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760905950522, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441, 40926265905, 45507564321, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0, 0, 0, 45507564306, 47574517602, 0,
  0, 0, 18630611475, 22588918179, 27181681059, 0, 36344965539, 40926265875, 45507564579, 47556621907, 0, 0,
  0, 0, 23211909924, 27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 47574517540, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36946650981, 0, 45507551541, 47554533941, 0, 0, 0, 0,
  0, 0, 32373953574, 36946650198, 0, 45507285846, 47574517542, 0, 0, 0, 0, 0,
  0, 0, 36946920039, 41390589287, 0, 47556736359, 0, 0, 0, 0, 0, 0,
  0, 0, 41394906744, 45400413816, 47568922232, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43843217289, 47568922505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47569072794, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2023371044, 2271555876, 0, 0, 2973067044, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309182503, 0, 0, 2973057639, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2973057656
]⟩

private def group11_seed13 : TriangleEightLiftSeed :=
  {
    report := ⟨53086468000535, group11_pathWords13, 3, [3, 6, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 36,
    validPaths := (show group11_pathWords13.checked 53086468000535 = true from checked_of_cells (cells := group11_pathCells13) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells14 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w562, none, some w558, some w507, some w4945, none, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, none, none, some w494, some w5744, none, none, none, none,
  none, some w40, none, none, none, none, some w10953, none, none, none, none, none,
  none, some w42, none, none, some w511, some w9050, none, none, none, none, none, none,
  none, some w43, none, some w508, some w6801, none, none, none, none, none, none, none,
  none, some w46, none, some w5185, none, none, none, none, none, none, none, none,
  none, some w49, some w6800, none, none, none, none, none, none, none, none, none,
  none, some w4735, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w16105, some w29, some w6637, some w706, some w4685, some w4900, some w435, none,
  none, none, some w48, some w71, some w33, some w831, none, some w673, some w770, some w438, some w1459, none,
  none, none, some w441, none, none, none, some w922, some w36, some w102, some w4706, none, none,
  none, none, some w95, some w57, none, some w5411, some w500, some w718, some w16439, none, none, none,
  none, none, some w99, some w54, none, none, some w590, some w8918, none, none, none, none,
  none, none, some w101, some w55, some w557, some w589, some w13922, none, none, none, none, none,
  none, none, some w105, some w551, some w849, some w13921, none, none, none, none, none, none,
  none, none, some w106, some w16391, some w7631, none, none, none, none, none, none, none,
  none, none, some w4474, some w7634, none, none, none, none, none, none, none, none,
  none, none, some w1399, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w20066, none, none, some w3742, some w20255, none, none, none, none,
  none, none, none, none, none, some w20194, some w1755, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11845
]
private def group11_pathWords14 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 662372242465, 728055043105, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 728121028900, 761105189156, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760907794277, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 728117617750, 761140946006, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 728048485735, 761158321511, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760907781752, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761156490281, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760905950522, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 23211909921, 27792655665, 32373953569, 36344932641, 40860275745, 45507564321, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0, 36947060034, 41398265154, 45507564306, 47572280642, 0,
  0, 0, 18630611475, 0, 0, 0, 36344965539, 40926265875, 45507564579, 47556621907, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 36344932644, 40926261540, 45507564324, 47556621140, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 0, 45507351109, 47571309125, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 47556621142, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 40853718375, 45503104359, 47556605287, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 45403694904, 47551178552, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43896951849, 47571162153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178554, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022839126, 0, 0, 2843944022, 2972287830, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2837525863, 2972861799, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2972288826
]⟩

private def group11_seed14 : TriangleEightLiftSeed :=
  {
    report := ⟨53086476452631, group11_pathWords14, 3, [5, 6, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 36,
    validPaths := (show group11_pathWords14.checked 53086476452631 = true from checked_of_cells (cells := group11_pathCells14) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells15 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w991, some w779, some w5732, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, some w4943, none, none, none,
  none, some w14124, none, none, none, some w4092, none, some w30, some w10964, none, none, none,
  none, some w45, none, none, some w539, some w534, some w44258, some w45198, none, none, none, none,
  none, some w40, none, none, none, none, some w1682, none, none, none, none, none,
  none, some w42, none, none, some w22695, some w1430, none, none, none, none, none, none,
  none, some w43, none, some w16891, some w12348, none, none, none, none, none, none, none,
  none, some w46, some w4291, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4222, some w138, some w29, some w1033, some w8845, none, some w108, some w64, none,
  none, none, some w4221, some w1835, some w33, none, none, none, none, none, some w12105, none,
  none, none, some w35187, some w13688, some w16132, some w16182, none, some w36, some w102, none, none, none,
  none, none, some w4228, some w57, none, some w16267, some w910, some w16387, some w1783, none, none, none,
  none, none, some w4230, some w54, some w816, some w778, some w21326, some w1565, none, none, none, none,
  none, none, some w4235, some w55, none, some w16365, some w12106, none, none, none, none, none,
  none, none, some w4243, some w60, some w4252, some w39631, none, none, none, none, none, none,
  none, none, some w4247, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w33378, none, some w33670, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1082
]
private def group11_pathWords15 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 581519424145, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 700507972930, 0, 0, 0,
  0, 298089322915, 0, 0, 0, 581519415715, 0, 728121033235, 762767103011, 0, 0, 0,
  0, 371390558500, 0, 0, 591146415700, 662249698900, 700507649620, 762796209748, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 761192280645, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 700507956310, 761192260694, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 700507637095, 762796197223, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 726170621560, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 27181750833, 31763610257, 0, 40926265905, 45507564577, 0,
  0, 0, 13313205570, 18630611250, 23211909906, 0, 0, 0, 0, 0, 47672943938, 0,
  0, 0, 18630215955, 23211415971, 27181680915, 31763630355, 0, 40926265875, 45507564579, 0, 0, 0,
  0, 0, 23211873060, 27793174820, 0, 36795741780, 41390601812, 45385676372, 47574517540, 0, 0, 0,
  0, 0, 27792585285, 32373936709, 36946650981, 41390606181, 43781747269, 47574516293, 0, 0, 0, 0,
  0, 0, 32364504150, 36946650198, 0, 43781727318, 47674762326, 0, 0, 0, 0, 0,
  0, 0, 36795729255, 41390589287, 45385663847, 47672608103, 0, 0, 0, 0, 0, 0,
  0, 0, 38975854200, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299688532, 0, 2736359204, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2737067640
]⟩

private def group11_seed15 : TriangleEightLiftSeed :=
  {
    report := ⟨53086203757079, group11_pathWords15, 3, [3, 7, 9]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords15.checked 53086203757079 = true from checked_of_cells (cells := group11_pathCells15) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells16 : List (Option (WordWitness 11)) := [
  none, some w12206, some w32, some w10864, some w670, some w10876, none, some w538, none, some w61, none, none,
  none, none, some w10863, some w669, some w10875, none, some w537, none, none, some w2952, none, none,
  none, none, none, none, none, none, none, some w30, some w2865, none, none, none,
  none, some w45, some w953, none, none, none, none, some w300, none, none, none, none,
  none, some w40, some w1042, some w14202, none, some w1034, some w2013, none, none, none, none, none,
  none, some w42, some w1050, none, some w9865, some w16970, none, none, none, none, none, none,
  none, some w12259, none, none, some w44866, none, none, none, none, none, none, none,
  none, some w12285, none, some w22787, none, none, none, none, none, none, none, none,
  none, some w12293, some w16952, none, none, none, none, none, none, none, none, none,
  none, some w3372, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1236, some w1192, some w1086, some w35575, some w9603, some w710, some w10627, some w108, some w64, none,
  none, none, some w48, some w1095, some w35574, some w9602, some w709, some w10626, none, none, none, none,
  none, none, none, some w676, some w10588, none, none, some w36, some w1063, none, none, none,
  none, none, some w1246, some w57, none, none, none, none, some w4919, none, none, none,
  none, none, some w99, some w54, some w1352, some w16330, some w1440, some w21486, none, none, none, none,
  none, none, some w861, some w55, some w1408, some w12029, some w4705, none, none, none, none, none,
  none, none, some w899, some w12009, none, some w39225, none, none, none, none, none, none,
  none, none, some w923, some w12023, some w21550, none, none, none, none, none, none, none,
  none, none, some w1048, some w2319, none, none, none, none, none, none, none, none,
  none, none, some w5711, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w15846, none, none, some w33976, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5387
]
private def group11_pathWords16 : PathTable 11 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 581519909665, 0, 728121033265, 0, 0,
  0, 0, 302116348690, 362514326290, 430965367570, 0, 581519909650, 0, 0, 761192281410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818928035, 0, 0, 0,
  0, 371390558500, 435815067940, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 517982987365, 591146403445, 0, 700386477925, 761192281669, 0, 0, 0, 0, 0,
  0, 517982987350, 591146403190, 0, 700386477910, 761192281414, 0, 0, 0, 0, 0, 0,
  0, 591146403415, 0, 0, 760807507543, 0, 0, 0, 0, 0, 0, 0,
  0, 662249432440, 0, 760807507320, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386269065, 761052682121, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052625050, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23459373857, 27737563937, 31764095777, 36327498529, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18648507154, 23459373842, 27737563922, 31764095762, 36327498514, 0, 0, 0, 0,
  0, 0, 0, 23211885075, 27238416915, 0, 0, 40926265875, 45507494419, 0, 0, 0,
  0, 0, 23498207524, 27793174820, 0, 0, 0, 0, 47574517588, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36946650213, 41390589557, 43793352549, 47550469221, 0, 0, 0, 0,
  0, 0, 32373936710, 36946650198, 41390589302, 43793352534, 47550469206, 0, 0, 0, 0, 0,
  0, 0, 36946650199, 41390589527, 0, 47550469207, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589304, 43774141816, 47574500728, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774138249, 47565789065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551183002, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165638, 0, 0, 2971904326, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2972861816
]⟩

private def group11_seed16 : TriangleEightLiftSeed :=
  {
    report := ⟨53088079077911, group11_pathWords16, 3, [5, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords16.checked 53088079077911 = true from checked_of_cells (cells := group11_pathCells16) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells17 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w16743, none, none, some w507, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, some w912, none, some w16910, some w300, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, some w16909, some w5743, none, none, none, none, none, none,
  none, some w43, none, some w508, some w22798, none, none, none, none, none, none, none,
  none, some w46, none, some w6023, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1429, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, some w1719, some w16205, some w827, some w108, some w13887, none,
  none, none, some w48, some w71, some w33, some w16146, none, some w836, some w770, some w13886, some w1459, none,
  none, none, none, none, some w854, none, none, some w36, some w102, some w1400, none, none,
  none, none, some w95, some w57, some w16192, some w1564, some w16304, some w16395, some w1915, none, none, none,
  none, none, some w99, some w54, none, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, some w16303, some w589, some w10735, none, none, none, none, none,
  none, none, some w105, some w551, some w849, some w21481, none, none, none, none, none, none,
  none, none, some w106, some w58, some w21495, none, none, none, none, none, none, none,
  none, none, some w98, some w16425, none, none, none, none, none, none, none, none,
  none, none, some w21494, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4045, none, none, some w3742, some w20240, none, none, none, none,
  none, none, none, none, none, some w1351, some w1755, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7530
]
private def group11_pathWords17 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 0, 662372242465, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 581525188900, 0, 727300190500, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 727260936310, 761052633206, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 728048485735, 760819065735, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807511672, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858042, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27792851505, 32273683489, 36345324321, 40926265905, 45456261921, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27786908994, 0, 36345324306, 41398265154, 45456261906, 47572280642, 0,
  0, 0, 0, 0, 27792851475, 0, 0, 40926265875, 45507564579, 47551178627, 0, 0,
  0, 0, 23211909924, 27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 47550330452, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 47551191158, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 40853718375, 45503104359, 47550338407, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47551191608, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47550330457, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551191098, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2016486486, 0, 0, 2843944022, 2971896150, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2735883623, 2972861799, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2972861850
]⟩

private def group11_seed17 : TriangleEightLiftSeed :=
  {
    report := ⟨53090234417687, group11_pathWords17, 3, [5, 6, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 36,
    validPaths := (show group11_pathWords17.checked 53090234417687 = true from checked_of_cells (cells := group11_pathCells17) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells18 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w991, none, some w924, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, some w912, none, some w645, some w10962, none, none, none, none,
  none, some w40, none, none, none, none, some w1682, none, none, none, none, none,
  none, some w42, none, none, some w1065, some w22849, none, none, none, none, none, none,
  none, some w43, none, none, some w1536, none, none, none, none, none, none, none,
  none, some w46, none, some w12338, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w724, some w29, some w1719, some w1438, some w827, some w108, some w64, none,
  none, none, some w48, some w71, some w33, none, none, some w836, none, none, some w9728, none,
  none, none, some w441, none, some w854, none, some w922, some w36, some w102, some w12074, none, none,
  none, none, some w95, some w57, some w1060, some w1564, some w910, some w866, some w1783, none, none, none,
  none, none, some w99, some w54, some w816, none, some w865, some w13944, none, none, none, none,
  none, none, some w101, some w55, none, some w9677, some w1667, none, none, none, none, none,
  none, none, some w105, some w60, some w1428, some w10754, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, some w13931, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w33334, none, none, some w4879, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w13582
]
private def group11_pathWords18 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 581525188900, 0, 700391650900, 761192081188, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 761192280645, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 700386220150, 761192071798, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 761191875943, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 761192071800, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27792851505, 31763634737, 36345324321, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 36345324306, 0, 0, 47574505074, 0,
  0, 0, 18630611475, 0, 27792851475, 0, 36344965539, 40926265875, 45507564579, 47554386339, 0, 0,
  0, 0, 23211909924, 27793174820, 31769375012, 36345324324, 41390601812, 43798525524, 47574517540, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36946650981, 0, 43774478181, 47574493029, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 43774347606, 47574492246, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774138759, 47574504487, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565989274, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2267261268, 0, 0, 2972874324, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2973405816
]⟩

private def group11_seed18 : TriangleEightLiftSeed :=
  {
    report := ⟨53090762965527, group11_pathWords18, 3, [3, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords18.checked 53090762965527 = true from checked_of_cells (cells := group11_pathCells18) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells19 : List (Option (WordWitness 11)) := [
  none, some w5170, some w9808, some w20, none, none, some w16761, some w538, none, some w3936, none, none,
  none, none, some w19, none, none, none, some w537, none, some w3935, some w22866, none, none,
  none, some w14124, none, none, none, none, none, some w9031, some w45193, none, none, none,
  none, some w10871, none, none, none, some w534, some w16904, some w22870, none, none, none, none,
  none, some w10883, none, none, none, none, some w22869, none, none, none, none, none,
  none, some w10892, none, none, none, some w22808, none, none, none, none, none, none,
  none, some w10904, none, some w44380, some w45039, none, none, none, none, none, none, none,
  none, none, some w22699, some w4736, none, none, none, none, none, none, none, none,
  none, some w4730, some w12329, none, none, none, none, none, none, none, none, none,
  none, some w45194, none, none, none, none, none, none, none, none, none, none,
  none, none, some w16083, some w35052, some w138, some w29, some w20701, some w4060, some w2369, some w3907, some w9692, none,
  none, none, some w16095, some w1835, some w33, none, some w4059, some w11972, some w3906, some w4477, some w39629, none,
  none, none, some w1884, some w13688, none, some w5403, some w10630, some w8867, some w8896, some w39630, none, none,
  none, none, some w35490, some w10592, none, none, some w16297, some w737, some w2272, none, none, none,
  none, none, some w35870, some w10612, none, some w778, some w16388, some w21504, none, none, none, none,
  none, none, some w36419, some w10624, none, some w38628, some w21524, none, none, none, none, none,
  none, none, some w36802, none, some w38521, some w39327, none, none, none, none, none, none,
  none, none, none, some w38492, none, none, none, none, none, none, none, none,
  none, none, some w4698, some w10740, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w33464, some w8110, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9529
]
private def group11_pathWords19 : PathTable 11 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 0, 0, 508225533985, 581519909665, 0, 727013884705, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 581519909650, 0, 727013884690, 762697906226, 0, 0,
  0, 298089322915, 0, 0, 0, 0, 0, 727013884435, 762697906211, 0, 0, 0,
  0, 371382631060, 0, 0, 0, 662249698900, 726170891860, 762796602964, 0, 0, 0, 0,
  0, 444563958085, 0, 0, 0, 0, 762796214117, 0, 0, 0, 0, 0,
  0, 515953562710, 0, 0, 0, 760884139094, 0, 0, 0, 0, 0, 0,
  0, 558675608935, 0, 702262363495, 761057068391, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 700643038840, 761192011384, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700390532425, 761056945481, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 762697906234, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9537213585, 13563745425, 18630613553, 23211909921, 27189196833, 31764087585, 36344994353, 39819117345, 45438367777, 0,
  0, 0, 15156463890, 18630611250, 23211909906, 0, 31764087570, 36344992050, 39819117330, 45438367794, 47668619138, 0,
  0, 0, 18630611235, 23211415971, 0, 31764087315, 36344992035, 39819117075, 45438367779, 47668619139, 0, 0,
  0, 0, 23211483540, 27785247380, 0, 0, 38976124500, 43774408276, 47566059092, 0, 0, 0,
  0, 0, 27786352965, 32247097669, 0, 41390606181, 45385680741, 47555258693, 0, 0, 0, 0,
  0, 0, 32264787030, 34917225558, 0, 43891397718, 47566066774, 0, 0, 0, 0, 0,
  0, 0, 35200255335, 0, 43790189927, 47555626343, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 43781478008, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43797407049, 47555503433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2435348052, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2743559497
]⟩

private def group11_seed19 : TriangleEightLiftSeed :=
  {
    report := ⟨53088359563783, group11_pathWords19, 3, [3, 8, 9]⟩,
    ears := ⟨#[]⟩,
    edges := 22,
    validPaths := (show group11_pathWords19.checked 53088359563783 = true from checked_of_cells (cells := group11_pathCells19) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells20 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1668, some w7678, none, some w16806, some w869, some w61, none, none,
  none, some w216, some w19, some w2858, some w7677, none, some w42745, some w868, some w253, none, none, none,
  none, none, some w1126, some w648, none, some w9003, some w7698, some w30, some w2324, none, none, none,
  none, some w221, some w22170, none, some w4940, some w3045, none, some w300, none, none, none, none,
  none, some w223, none, none, none, none, some w356, none, none, none, none, none,
  none, some w224, none, none, some w6021, some w5743, none, none, none, none, none, none,
  none, some w229, none, none, some w16972, none, none, none, none, none, none, none,
  none, some w230, none, some w2274, none, none, none, none, none, none, none, none,
  none, some w238, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, some w6643, some w8856, some w880, some w754, some w64, none,
  none, none, some w48, some w71, some w33, some w6642, some w8855, some w879, some w759, some w270, none, none,
  none, none, none, some w3750, some w854, some w727, some w6662, some w36, some w294, none, none, none,
  none, none, some w637, some w257, some w20877, some w3343, some w7111, none, none, none, none, none,
  none, none, some w735, some w261, none, none, none, some w533, none, none, none, none,
  none, none, some w777, some w271, none, some w10707, some w21556, none, none, none, none, none,
  none, none, some w791, some w278, some w7616, some w2318, none, none, none, none, none, none,
  none, none, some w701, some w262, some w249, none, none, none, none, none, none, none,
  none, none, some w560, some w652, none, none, none, none, none, none, none, none,
  none, none, some w3915
]
private def group11_pathWords20 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 581525193265, 654820287265, 728121033265, 0, 0,
  0, 251665994770, 298089816850, 371390562610, 444685656850, 0, 581525193010, 654820287250, 728121033010, 0, 0, 0,
  0, 0, 371390562835, 444690940435, 0, 581525193235, 654820655635, 728121033235, 761373624739, 0, 0, 0,
  0, 371390558740, 444686021140, 0, 581525189140, 654820651540, 0, 761192281684, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 0, 700637878390, 761052633206, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 0, 761320346983, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 760807183992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27792876321, 32368796449, 36344996641, 40926290721, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 32368796434, 36344996626, 40926290706, 45507564562, 0, 0,
  0, 0, 0, 23211910163, 27792851475, 32374080019, 36345365011, 40926265875, 45507564563, 0, 0, 0,
  0, 0, 23211909908, 27793175060, 32369160724, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 0, 27793174853, 32373940549, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 0, 43776317558, 47582521686, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 43789867399, 47550448999, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47585851546
]⟩

private def group11_seed20 : TriangleEightLiftSeed :=
  {
    report := ⟨54739493470751, group11_pathWords20, 3, [6]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords20.checked 54739493470751 = true from checked_of_cells (cells := group11_pathCells20) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells21 : List (Option (WordWitness 11)) := [
  none, some w6760, some w14119, some w5727, some w1668, some w5730, some w1461, none, some w43540, some w61, none, none,
  none, some w41084, some w5726, some w2858, some w5729, some w3925, none, some w43539, some w253, none, none, none,
  none, none, some w1126, some w648, some w1115, none, some w9015, some w30, some w16974, none, none, none,
  none, none, some w22182, some w42453, none, some w43542, some w3631, some w22838, none, none, none, none,
  none, some w6771, none, none, some w43538, none, some w44932, none, none, none, none, none,
  none, some w6777, none, none, none, some w8339, none, none, none, none, none, none,
  none, some w6781, none, none, some w14285, none, none, none, none, none, none, none,
  none, some w6786, none, some w45028, none, none, none, none, none, none, none, none,
  none, some w6791, some w14318, none, none, none, none, none, none, none, none, none,
  none, some w3371, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w35073, some w7550, some w16118, some w3214, some w5666, some w37040, some w21190, some w435, none,
  none, none, some w13665, some w7063, some w13692, some w3213, some w5665, some w37039, some w21189, some w438, none, none,
  none, none, none, some w3750, some w1264, some w727, some w1215, some w36, some w294, none, none, none,
  none, none, none, some w35945, some w20896, some w37393, some w3596, some w5707, none, none, none, none,
  none, none, some w13724, some w6655, some w37038, some w37844, none, some w39604, none, none, none, none,
  none, none, some w13752, some w6673, none, none, some w21498, none, none, none, none, none,
  none, none, some w16283, some w7120, none, some w39408, none, none, none, none, none, none,
  none, none, some w16341, some w6704, some w12103, none, none, none, none, none, none, none,
  none, none, some w16376, some w2011, none, none, none, none, none, none, none, none,
  none, none, some w5713
]
private def group11_pathWords21 : PathTable 11 := ⟨#[
  0, 157463045425, 229370340385, 320385471265, 371390562865, 444690879265, 517986402865, 0, 654825509665, 728121033265, 0, 0,
  0, 229370340370, 320385471250, 371390562610, 444690879250, 517986402610, 0, 654825509650, 728121033010, 0, 0, 0,
  0, 0, 371390562835, 444690940435, 517986402835, 0, 654825570835, 728121033235, 761460717139, 0, 0, 0,
  0, 0, 444690936340, 517986398740, 0, 654825566740, 728121029140, 761105189284, 0, 0, 0, 0,
  0, 444690866485, 0, 0, 654825496885, 0, 760824301413, 0, 0, 0, 0, 0,
  0, 517984097110, 0, 0, 0, 761052960886, 0, 0, 0, 0, 0, 0,
  0, 591164159335, 0, 0, 760801962375, 0, 0, 0, 0, 0, 0, 0,
  0, 662533527160, 0, 761052943992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 704931784585, 761320007561, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760802080922, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14335646273, 20024091953, 23211910177, 27793183521, 32374018849, 36350219041, 40926597921, 45507564321, 0,
  0, 0, 14335646274, 20024091954, 23211910162, 27793183506, 32374018834, 36350219026, 40926597906, 45507564306, 0, 0,
  0, 0, 0, 23211910163, 27793179155, 32374080019, 36950065683, 40926265875, 45507564563, 0, 0, 0,
  0, 0, 0, 27793183508, 32374075924, 36950061588, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 0, 27793178933, 32374006069, 36350206261, 40926593333, 0, 47591294821, 0, 0, 0, 0,
  0, 0, 32374002518, 36947759958, 0, 0, 47551518838, 0, 0, 0, 0, 0,
  0, 0, 36947703143, 41408345447, 0, 47565808999, 0, 0, 0, 0, 0, 0,
  0, 0, 41407436408, 44058236536, 47582500472, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 44043691913, 47550130057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47569074330
]⟩

private def group11_seed21 : TriangleEightLiftSeed :=
  {
    report := ⟨56659343852319, group11_pathWords21, 3, [7]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords21.checked 56659343852319 = true from checked_of_cells (cells := group11_pathCells21) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells22 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w892, none, some w1353, some w61, none, none,
  none, none, some w19, none, none, some w891, none, none, none, some w1811, none, none,
  none, none, none, none, none, none, some w780, some w30, some w1737, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, none, some w5739, some w478, some w9889, none, none, none, none, none,
  none, some w42, none, none, none, some w3939, none, none, none, none, none, none,
  none, some w43, some w954, none, some w9044, none, none, none, none, none, none, none,
  none, some w46, none, some w1863, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1893, none, none, none, none, none, none, none, none, none, none,
  none, none, some w940, some w875, some w715, some w29, some w1083, some w7566, some w593, some w38220, some w8221, none,
  none, none, some w48, some w714, some w33, some w1087, some w7565, none, some w38219, some w8220, none, none,
  none, none, none, none, none, none, none, some w36, some w802, none, none, none,
  none, none, some w969, some w57, none, none, some w5690, some w493, some w2521, none, none, none,
  none, none, some w1070, some w54, none, some w486, some w5972, some w10728, none, none, none, none,
  none, none, some w1164, some w55, some w1062, none, some w8907, none, none, none, none, none,
  none, none, some w1265, some w38218, some w7623, some w39274, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w13905, none, none, none, none, none, none, none, none,
  none, none, some w9709, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w33495, none, some w1755, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w13574
]
private def group11_pathWords22 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 663696523825, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 508224447250, 0, 0, 0, 761191163202, 0, 0,
  0, 0, 0, 0, 0, 0, 663696523795, 728121033235, 760818858147, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 663696380485, 728120889925, 760822211429, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 760807523414, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655570912615, 0, 760822211431, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760818842264, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620682, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 36946990113, 41477825313, 45504357153, 0,
  0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226, 0, 41477825298, 45504357138, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45221233171, 0, 0, 0,
  0, 0, 23211946276, 27793174820, 0, 0, 41481023780, 45507555620, 47574447700, 0, 0, 0,
  0, 0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 47550199877, 0, 0, 0, 0,
  0, 0, 32383247446, 36946650198, 40973182038, 0, 47551388214, 0, 0, 0, 0, 0,
  0, 0, 37095621991, 41477608295, 45504140135, 47551390567, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47550190729, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551379002, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2554467175, 0, 2972861799, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2973127817
]⟩

private def group11_seed22 : TriangleEightLiftSeed :=
  {
    report := ⟨61882040865303, group11_pathWords22, 3, [6, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords22.checked 61882040865303 = true from checked_of_cells (cells := group11_pathCells22) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells23 : List (Option (WordWitness 11)) := [
  none, some w14113, some w41068, some w20, some w6337, none, some w892, some w538, some w869, none, some w45302, none,
  none, some w14120, some w19, some w6336, none, some w891, some w537, some w868, some w14256, none, none, none,
  none, some w190, some w12224, none, some w7196, some w2236, some w2523, some w14255, none, none, none, none,
  none, some w41434, none, none, none, none, some w2323, some w8349, none, none, none, none,
  none, some w41854, none, none, some w43333, some w44292, some w45239, none, none, none, none, none,
  none, some w42317, none, none, none, some w45298, none, none, none, none, none, none,
  none, some w42945, none, some w22700, some w45240, none, none, none, none, none, none, none,
  none, some w43332, some w22699, some w45238, none, none, none, none, none, none, none, none,
  none, none, some w10967, none, none, none, none, none, none, none, none, none,
  none, some w16983, none, none, none, none, none, none, none, none, none, none,
  none, none, some w35015, some w13668, some w442, some w9593, some w6639, some w710, some w880, some w7110, none, none,
  none, none, none, some w1835, some w9592, some w6638, some w709, some w879, some w2136, some w13875, none, none,
  none, none, some w1884, some w20640, some w11941, some w2515, some w2516, some w5426, some w13876, none, none, none,
  none, none, some w35495, some w35905, none, none, none, some w4473, some w9735, none, none, none,
  none, none, some w35904, some w36455, none, some w37589, some w38377, some w39779, none, none, none, none,
  none, none, some w36453, some w37168, some w37595, some w21332, some w39687, none, none, none, none, none,
  none, none, some w37166, some w37594, some w38378, some w39673, none, none, none, none, none, none,
  none, none, some w37588, some w38376, some w39671, none, none, none, none, none, none, none,
  none, none, none, some w39783
]
private def group11_pathWords23 : PathTable 11 := ⟨#[
  0, 153080985745, 217505495185, 298089816865, 371390194465, 0, 508224447265, 581519909665, 654820287265, 0, 767261309073, 0,
  0, 250272516370, 298089816850, 371390194450, 0, 508224447250, 581519909650, 654820287250, 705825378610, 0, 0, 0,
  0, 298089816595, 371390194195, 0, 508224446995, 581519909395, 654820286995, 705825378595, 0, 0, 0, 0,
  0, 371389969060, 0, 0, 0, 0, 700643309140, 765336254036, 0, 0, 0, 0,
  0, 444681366085, 0, 0, 623619901285, 700643051365, 765335996261, 0, 0, 0, 0, 0,
  0, 517832090710, 0, 0, 0, 767240537174, 0, 0, 0, 0, 0, 0,
  0, 588732056935, 0, 700643296615, 765336241511, 0, 0, 0, 0, 0, 0, 0,
  0, 623619888760, 700643038840, 765335983736, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 765481805705, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 764932482378, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11347064977, 15642032273, 18630613537, 23211582241, 27792810785, 31764095777, 36344996641, 40926267937, 0, 0,
  0, 0, 0, 18630611250, 23211582226, 27792810770, 31764095762, 36344996626, 40926267954, 44114086162, 0, 0,
  0, 0, 18630611235, 23211581971, 27792810515, 31764095507, 36344996371, 40926267939, 44114086163, 0, 0, 0,
  0, 0, 23211872932, 27792585380, 0, 0, 0, 43513312852, 47808280148, 0, 0, 0,
  0, 0, 27792583237, 32364505669, 0, 38967478117, 43513055077, 47952533573, 0, 0, 0, 0,
  0, 0, 32364471382, 36795753558, 38976243830, 43790206038, 47833515094, 0, 0, 0, 0, 0,
  0, 0, 36795204967, 38976243047, 43513300327, 47808267623, 0, 0, 0, 0, 0, 0,
  0, 0, 38967465592, 43513042552, 47808009848, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 47953831817
]⟩

private def group11_seed23 : TriangleEightLiftSeed :=
  {
    report := ⟨88959930614279, group11_pathWords23, 3, [5]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords23.checked 88959930614279 = true from checked_of_cells (cells := group11_pathCells23) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells24 : List (Option (WordWitness 11)) := [
  none, some w339, some w1064, some w20, some w6337, some w7678, none, some w16804, some w869, none, some w2014, none,
  none, some w216, some w19, some w6336, some w7677, none, some w16803, some w868, some w253, none, none, none,
  none, some w190, some w12224, some w22168, none, some w42744, some w2523, some w305, none, none, none, none,
  none, some w221, none, none, some w4940, none, none, some w654, none, none, none, none,
  none, some w223, none, none, none, some w3496, some w12352, none, none, none, none, none,
  none, some w224, none, none, some w6021, some w14333, none, none, none, none, none, none,
  none, some w229, none, none, some w6804, none, none, none, none, none, none, none,
  none, some w230, some w44283, some w2239, none, none, none, none, none, none, none, none,
  none, some w238, some w1568, none, none, none, none, none, none, none, none, none,
  none, some w2161, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1085, some w370, some w442, some w29, some w6639, some w8856, some w880, some w7110, none, none,
  none, none, none, some w71, some w33, some w6638, some w8855, some w879, some w371, some w270, none, none,
  none, none, some w307, some w217, some w11941, some w20873, some w2516, some w434, some w294, none, none, none,
  none, none, some w1263, some w257, some w5405, some w13774, none, none, some w2855, none, none, none,
  none, none, some w1337, some w261, none, none, some w10701, some w16488, none, none, none, none,
  none, none, some w1398, some w271, none, some w3768, some w6726, none, none, none, none, none,
  none, none, some w1338, some w278, some w38509, some w2370, none, none, none, none, none, none,
  none, none, some w1266, some w262, some w1580, none, none, none, none, none, none, none,
  none, none, some w1339, some w2012
]
private def group11_pathWords24 : PathTable 11 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 371390194465, 444685656865, 0, 581524824865, 654820287265, 0, 767348401473, 0,
  0, 251665994770, 298089816850, 371390194450, 444685656850, 0, 581524824850, 654820287250, 728121033010, 0, 0, 0,
  0, 298089816595, 371390194195, 444685656595, 0, 581524824595, 654820286995, 728121032995, 0, 0, 0, 0,
  0, 371390558740, 0, 0, 581525189140, 0, 0, 765487248980, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 0, 700638136165, 765331081061, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 0, 700637878390, 767240214646, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 0, 764834039143, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 700638123640, 767240197752, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 765330810761, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 764845389978, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27792810785, 32368796449, 36344996641, 40926267937, 0, 0,
  0, 0, 0, 18630613554, 23211909906, 27792810770, 32368796434, 36344996626, 40926265650, 45507564562, 0, 0,
  0, 0, 18630613539, 23211909651, 27792810515, 32368796179, 36344996371, 40926265635, 45507564563, 0, 0, 0,
  0, 0, 23211909652, 27793175060, 31769375252, 36345324052, 0, 0, 47959275092, 0, 0, 0,
  0, 0, 27793170757, 32373940549, 0, 0, 43508139877, 47803107173, 0, 0, 0, 0,
  0, 0, 32373871702, 36946711638, 0, 43789883510, 47802127446, 0, 0, 0, 0, 0,
  0, 0, 36945610087, 41391572327, 43789882727, 47952512359, 0, 0, 0, 0, 0, 0,
  0, 0, 41373947512, 43789866616, 47833175672, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43507869577, 47802836873
]⟩

private def group11_seed24 : TriangleEightLiftSeed :=
  {
    report := ⟨88963940368911, group11_pathWords24, 3, [6]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords24.checked 88963940368911 = true from checked_of_cells (cells := group11_pathCells24) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells25 : List (Option (WordWitness 11)) := [
  none, some w9804, none, some w20, some w670, none, none, none, none, none, some w16986, none,
  none, some w9810, some w19, some w669, none, some w42450, none, none, some w9874, none, none, none,
  none, none, none, none, some w42449, none, none, some w9873, some w16982, none, none, none,
  none, some w10867, some w2235, some w9830, none, some w14224, none, some w45250, none, none, none, none,
  none, none, none, none, some w43841, none, some w4947, none, none, none, none, none,
  none, some w9829, none, none, none, some w45257, none, none, none, none, none, none,
  none, some w9841, none, none, some w22883, none, none, none, none, none, none, none,
  none, some w9857, none, some w45231, none, none, none, none, none, none, none, none,
  none, some w9868, some w45248, none, none, none, none, none, none, none, none, none,
  none, some w45221, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2629, some w9581, some w980, some w29, none, none, none, none, none, none,
  none, none, some w1883, some w979, some w33, some w35649, some w36581, some w37390, some w9655, some w9696, none, none,
  none, none, some w20574, some w35424, none, some w36582, some w37389, some w9654, some w9697, none, none, none,
  none, none, some w10571, some w9609, some w2717, some w16260, some w37842, some w3601, some w21584, none, none, none,
  none, none, some w1806, some w36407, none, some w13827, some w38519, some w39706, none, none, none, none,
  none, none, some w10620, some w9641, none, none, some w21585, none, none, none, none, none,
  none, none, some w10653, some w9666, none, some w39686, none, none, none, none, none, none,
  none, none, some w10689, some w9682, some w39700, none, none, none, none, none, none, none,
  none, none, some w10708, some w39701, none, none, none, none, none, none, none, none,
  none, none, some w10758, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w33607, none, some w34178, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w15960
]
private def group11_pathWords25 : PathTable 11 := ⟨#[
  0, 153168077905, 0, 298089816865, 362514326305, 0, 0, 0, 0, 0, 765487248977, 0,
  0, 251665990930, 298089816850, 362514326290, 0, 517986341170, 0, 0, 728120971570, 0, 0, 0,
  0, 0, 0, 0, 517986341155, 0, 0, 728120971555, 764863285667, 0, 0, 0,
  0, 348490663780, 444690800980, 517983049060, 0, 654825431380, 0, 765484040532, 0, 0, 0, 0,
  0, 0, 0, 0, 662265427525, 0, 765487248965, 0, 0, 0, 0, 0,
  0, 517983049030, 0, 0, 0, 765487224134, 0, 0, 0, 0, 0, 0,
  0, 591147390055, 0, 0, 765487224167, 0, 0, 0, 0, 0, 0, 0,
  0, 662265218680, 0, 765331794584, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700638848905, 765483831689, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 764861118618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124433, 18916942625, 23211909921, 0, 0, 0, 0, 0, 0,
  0, 0, 15729124626, 18916942610, 23211909906, 26929044018, 32374146322, 36950004018, 40926204210, 45507560722, 0, 0,
  0, 0, 18633818403, 22660350243, 0, 32374146323, 36950004003, 40926204195, 45507560723, 0, 0, 0,
  0, 0, 21804713828, 27793174868, 32373940564, 36350140756, 40926589268, 43790136916, 47842951508, 0, 0, 0,
  0, 0, 27793175061, 32231368261, 0, 40926589461, 43790136901, 47842752533, 0, 0, 0, 0,
  0, 0, 32373937478, 36946711878, 0, 0, 47842951510, 0, 0, 0, 0, 0,
  0, 0, 36946662503, 41391576167, 0, 47833455207, 0, 0, 0, 0, 0, 0,
  0, 0, 41390786168, 43789928056, 47842739480, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43777288073, 47842742665, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47803955354, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2590474580, 0, 2987947604, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2987747209
]⟩

private def group11_seed25 : TriangleEightLiftSeed :=
  {
    report := ⟨90469328511559, group11_pathWords25, 3, [3, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords25.checked 90469328511559 = true from checked_of_cells (cells := group11_pathCells25) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells26 : List (Option (WordWitness 11)) := [
  none, some w339, none, some w10862, none, none, none, none, none, none, some w16984, none,
  none, some w216, some w10861, none, some w41978, none, some w22494, some w4287, some w253, none, none, none,
  none, none, none, some w41977, none, some w43289, some w4507, some w305, some w16980, none, none, none,
  none, some w22088, none, none, some w42989, some w3045, none, some w654, none, none, none, none,
  none, some w22211, none, none, none, none, some w696, none, none, none, none, none,
  none, some w22329, some w6008, some w22517, none, some w16981, none, none, none, none, none, none,
  none, some w229, some w4098, none, some w12350, none, none, none, none, none, none, none,
  none, some w230, some w5458, some w45229, none, none, none, none, none, none, none, none,
  none, some w238, some w45228, none, none, none, none, none, none, none, none, none,
  none, some w7733, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7057, some w370, some w715, some w10580, none, none, some w10649, some w754, none, none,
  none, none, some w3745, some w714, some w10579, some w36029, some w36724, some w10648, some w759, some w270, none, none,
  none, none, none, none, some w36030, some w36723, some w37549, some w4695, some w294, none, none, none,
  none, none, some w3751, some w20775, none, some w3343, some w37679, none, some w13964, none, none, none,
  none, none, some w4056, some w20940, some w6268, some w21147, none, some w908, none, none, none, none,
  none, none, some w4064, some w271, some w4468, none, some w785, none, none, none, none, none,
  none, none, some w4067, some w278, none, some w39660, none, none, none, none, none, none,
  none, none, some w701, some w262, some w1580, none, none, none, none, none, none, none,
  none, none, some w5697, some w8925, none, none, none, none, none, none, none, none,
  none, none, some w9734, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w15872, none, some w8795, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w34173
]
private def group11_pathWords26 : PathTable 11 := ⟨#[
  0, 153168078145, 0, 298090799905, 0, 0, 0, 0, 0, 0, 765486130497, 0,
  0, 251665994770, 298090799890, 0, 444942598450, 0, 595245482290, 663696523570, 728121033010, 0, 0, 0,
  0, 0, 0, 444942598435, 0, 595245482275, 663696523555, 728121032995, 764845389987, 0, 0, 0,
  0, 371406287380, 0, 0, 590396142100, 654820651540, 0, 765487248980, 0, 0, 0, 0,
  0, 444942459205, 0, 0, 0, 0, 764834056037, 0, 0, 0, 0, 0,
  0, 522009580630, 582407558230, 650858599510, 0, 764845660278, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 655571895655, 0, 765330827655, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 700637865880, 765330827640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 765330827385, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 765330810762, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23212892961, 0, 0, 36899758881, 40926290721, 0, 0,
  0, 0, 15711228946, 18630615826, 23212892946, 27808912402, 32625738034, 36899758866, 40926290706, 45507564562, 0, 0,
  0, 0, 0, 0, 27808912403, 32625738019, 37202842643, 41481032723, 45507564563, 0, 0, 0,
  0, 0, 23211946516, 27808903700, 0, 36345360916, 40640328212, 0, 47842883156, 0, 0, 0,
  0, 0, 27793760581, 32625598789, 36400472389, 40678662469, 0, 47842953061, 0, 0, 0, 0,
  0, 0, 32383308886, 36946711638, 40973243478, 0, 47802128502, 0, 0, 0, 0, 0,
  0, 0, 37096605031, 41391572327, 0, 47802853767, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 47833175672, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43789866617, 47833175673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47802836874, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586920295, 0, 2989573479, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2987677305
]⟩

private def group11_seed26 : TriangleEightLiftSeed :=
  {
    report := ⟨98183087669775, group11_pathWords26, 3, [6, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords26.checked 98183087669775 = true from checked_of_cells (cells := group11_pathCells26) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells27 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w991, none, none, none, some w641, some w2278, none,
  none, none, some w19, none, none, none, none, none, none, some w2277, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, some w539, none, none, none, none, none, none, none,
  none, some w40, none, none, none, none, some w4520, none, none, none, none, none,
  none, some w42, some w901, none, none, some w548, none, none, none, none, none, none,
  none, some w43, none, none, none, none, none, none, none, none, none, none,
  none, some w46, some w498, some w10988, none, none, none, none, none, none, none, none,
  none, some w49, some w4298, none, none, none, none, none, none, none, none, none,
  none, some w17017, none, none, none, none, none, none, none, none, none, none,
  none, none, some w496, some w480, some w380, some w29, some w5653, none, some w1807, some w108, some w64, some w21671,
  none, none, some w48, some w389, some w33, none, none, none, none, some w817, some w21670, none,
  none, none, none, none, some w848, none, some w855, some w36, some w889, some w766, none, none,
  none, none, some w520, some w57, none, some w4686, some w910, some w4910, none, none, none, none,
  none, none, some w585, some w54, some w1088, none, none, some w5154, none, none, none, none,
  none, none, some w647, some w5671, none, some w5142, some w4080, none, none, none, none, none,
  none, none, some w717, some w60, some w569, some w828, none, none, none, none, none, none,
  none, none, some w762, some w58, some w8933, none, none, none, none, none, none, none,
  none, none, some w864, some w10787, none, none, none, none, none, none, none, none,
  none, none, some w2137, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4871, some w1082, some w20331, none, none, none, none, none, none,
  none, none, none, some w4873, some w20349, none, none, none, none, none, none, none,
  none, none, none, some w5933
]
private def group11_pathWords27 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 0, 0, 702637560865, 774544855841, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 774544855826, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 773651531621, 0, 0, 0, 0, 0,
  0, 517982987350, 582407496790, 0, 0, 773651601526, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 726673938040, 774544429976, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 774544429993, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 774544429978, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36899734065, 40926265905, 45507564577, 48409056033,
  0, 0, 15729124674, 18630611730, 23211909906, 0, 0, 0, 0, 43914847554, 48409056018, 0,
  0, 0, 0, 0, 27181681059, 0, 36899734035, 40926265875, 45489668627, 48409053603, 0, 0,
  0, 0, 23211880740, 27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 0, 27792708165, 32373936709, 36400468549, 0, 0, 48355706725, 0, 0, 0, 0,
  0, 0, 32366470230, 36393002070, 0, 43914830934, 48353220726, 0, 0, 0, 0, 0,
  0, 0, 36827186535, 41390589287, 45417121127, 48353225095, 0, 0, 0, 0, 0, 0,
  0, 0, 39479170680, 43774137976, 48353225080, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137977, 48409026873, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48409026874, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2468632184, 2737067640, 3022076280, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2737067641, 3025564217, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3025564218
]⟩

private def group11_seed27 : TriangleEightLiftSeed :=
  {
    report := ⟨299394789360151, group11_pathWords27, 3, [7, 8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 25,
    validPaths := (show group11_pathWords27.checked 299394789360151 = true from checked_of_cells (cells := group11_pathCells27) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells28 : List (Option (WordWitness 11)) := [
  none, some w304, some w346, some w1247, some w16726, none, some w4088, none, some w22593, some w164, some w1758, none,
  none, none, none, none, none, none, none, none, some w163, none, none, none,
  none, some w190, none, none, none, none, none, some w30, some w1248, none, none, none,
  none, some w334, none, some w5177, none, some w2197, none, none, none, none, none, none,
  none, some w323, none, none, none, none, some w2200, none, none, none, none, none,
  none, some w327, none, some w5181, none, some w9918, none, none, none, none, none, none,
  none, some w332, none, some w508, some w9920, none, none, none, none, none, none, none,
  none, some w335, none, none, none, none, none, none, none, none, none, none,
  none, some w341, some w5466, none, none, none, none, none, none, none, none, none,
  none, some w4738, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w442, some w1885, some w5654, some w13739, none, some w171, some w64, some w1757,
  none, none, some w420, none, none, none, some w4886, none, some w177, some w316, some w1784, none,
  none, none, some w307, some w217, none, some w5121, none, some w36, some w102, some w8257, none, none,
  none, none, some w536, some w5398, some w6649, none, some w2517, some w2477, none, none, none, none,
  none, none, some w577, some w394, none, some w3020, none, some w2413, none, none, none, none,
  none, none, some w606, some w412, some w7116, some w589, some w10780, none, none, none, none, none,
  none, none, some w620, some w551, some w849, some w12128, none, none, none, none, none, none,
  none, none, some w586, some w361, none, none, none, none, none, none, none, none,
  none, none, some w610, some w16545, none, none, none, none, none, none, none, none,
  none, none, some w4709, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w952, some w7529,
  some w15984, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10504, some w15994, none, none, none, none, none, none, none,
  none, none, none, some w15993
]
private def group11_pathWords28 : PathTable 11 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390555185, 0, 508219136545, 0, 662034610225, 728121033505, 774544857633, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 728121033490, 0, 0, 0,
  0, 298089816595, 0, 0, 0, 0, 0, 728121033235, 774544857635, 0, 0, 0,
  0, 371390554420, 0, 508292636980, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  0, 444690731845, 0, 0, 0, 0, 773944084325, 0, 0, 0, 0, 0,
  0, 517981942870, 0, 661982042230, 0, 773918988374, 0, 0, 0, 0, 0, 0,
  0, 591129691495, 0, 728048485735, 773944083815, 0, 0, 0, 0, 0, 0, 0,
  0, 661982041720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696108017545, 774544831145, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 774544830762, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909681, 27182799393, 31768289841, 0, 40926266145, 45507564577, 48409051937,
  0, 0, 14049315234, 0, 0, 0, 31763696034, 0, 40926266130, 45507564594, 48409051922, 0,
  0, 0, 18630613539, 23211909651, 0, 31768289811, 0, 40926265875, 45507564579, 48411288083, 0, 0,
  0, 0, 23211909684, 27256299828, 31768289844, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 0, 27793171269, 32373871429, 0, 41373894501, 0, 48353216357, 0, 0, 0, 0,
  0, 0, 32373879894, 36945605718, 41376045174, 45503030358, 48371505238, 0, 0, 0, 0, 0,
  0, 0, 36945741159, 40853718375, 45503104359, 48353215847, 0, 0, 0, 0, 0, 0,
  0, 0, 41376044664, 43506751096, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43541424009, 48410858153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48409051946, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2557891617, 2844082977,
  3023608353, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2719171977, 3025679017, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3025678634
]⟩

private def group11_seed28 : TriangleEightLiftSeed :=
  {
    report := ⟨299239138673207, group11_pathWords28, 3, [0, 8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 17,
    validPaths := (show group11_pathWords28.checked 299239138673207 = true from checked_of_cells (cells := group11_pathCells28) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells29 : List (Option (WordWitness 11)) := [
  none, some w22009, some w22019, some w3485, some w9813, some w7675, some w10894, some w538, none, some w14258, some w14353, none,
  none, none, some w3484, none, some w7674, none, some w537, none, some w14257, some w8355, none, none,
  none, some w12215, none, some w12236, none, some w2236, none, none, some w22973, none, none, none,
  none, some w22100, none, some w1566, none, some w16840, none, none, none, none, none, none,
  none, none, none, some w7690, none, some w8323, some w22972, none, none, none, none, none,
  none, some w22282, none, none, none, none, none, none, none, none, none, none,
  none, some w22405, none, some w8322, some w4737, none, none, none, none, none, none, none,
  none, some w22506, none, some w14352, none, none, none, none, none, none, none, none,
  none, none, some w17026, none, none, none, none, none, none, none, none, none,
  none, some w10996, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11915, some w3585, some w16155, some w3339, some w10647, some w754, some w21374, some w21712,
  none, none, some w20538, some w3748, some w3584, some w11940, some w3338, some w1096, some w759, some w13877, some w21711, none,
  none, none, some w11916, some w217, some w16156, some w11962, some w3218, some w2189, none, some w8939, none, none,
  none, none, some w20668, none, some w1914, some w1964, some w16312, some w10698, none, none, none, none,
  none, none, none, some w8844, some w7582, some w13818, some w8206, some w8941, none, none, none, none,
  none, none, some w20871, some w21031, none, none, none, none, none, none, none, none,
  none, none, some w21032, some w21139, some w8205, some w14014, none, none, none, none, none, none,
  none, none, some w21140, some w8884, some w16548, none, none, none, none, none, none, none,
  none, none, none, some w16549, none, none, none, none, none, none, none, none,
  none, none, some w10800, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w20068, none, none, some w6610,
  some w5932, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w20180, some w34418, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6614
]
private def group11_pathWords29 : PathTable 11 := ⟨#[
  0, 181807904305, 233951222305, 299196965665, 363335137825, 444684673825, 517884754465, 581519909665, 0, 709903213345, 775651998241, 0,
  0, 0, 299196965650, 0, 444684673810, 0, 581519909650, 0, 709903213330, 774614054450, 0, 0,
  0, 315804197395, 0, 444684673555, 0, 581519909395, 0, 0, 775652006435, 0, 0, 0,
  0, 387104274580, 0, 517981943380, 0, 654817962580, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 581482752325, 0, 696110254405, 775651996325, 0, 0, 0, 0, 0,
  0, 517885010230, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 589578769255, 0, 696110107015, 774540274055, 0, 0, 0, 0, 0, 0, 0,
  0, 637167285880, 0, 774606239352, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 774606382985, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 775651995946, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19737754145, 22708445985, 27792792097, 32367797025, 36848417313, 40926290721, 44368950833, 48480215841,
  0, 0, 14621951394, 18699810354, 22708445970, 27792792114, 32367797010, 36344994354, 40926290706, 44368950834, 48480215826, 0,
  0, 0, 19737762339, 23211909651, 27792792099, 32367813139, 36344994339, 40926290451, 0, 48413378403, 0, 0,
  0, 0, 24196315284, 0, 32373880404, 36945606228, 40926128724, 43506890900, 0, 0, 0, 0,
  0, 0, 0, 31726938437, 36342769989, 40926122661, 43543660869, 48479998821, 0, 0, 0, 0,
  0, 0, 32367813174, 36848673078, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36848673639, 39822955367, 43543513479, 48412889959, 0, 0, 0, 0, 0, 0,
  0, 0, 39822964344, 43506881688, 48412898936, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 48412977033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48478249770, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2022988321, 0, 0, 2839896865,
  3025549857, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2741324167, 3025806183, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3025547562
]⟩

private def group11_seed29 : TriangleEightLiftSeed :=
  {
    report := ⟨300615633752583, group11_pathWords29, 3, [0, 6, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords29.checked 300615633752583 = true from checked_of_cells (cells := group11_pathCells29) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells30 : List (Option (WordWitness 11)) := [
  none, some w16713, some w16714, some w20, some w9813, some w9821, some w10894, some w14195, none, some w14260, some w14353, none,
  none, none, some w19, none, some w9820, none, some w14194, none, some w14259, some w315, none, none,
  none, some w190, none, some w14146, none, some w14198, none, none, some w1248, none, none, none,
  none, some w16724, none, some w1566, none, some w9016, none, none, none, none, none, none,
  none, some w16732, none, some w7690, none, some w8323, some w17032, none, none, none, none, none,
  none, none, none, none, none, some w17031, none, none, none, none, none, none,
  none, some w16818, none, some w8322, some w4737, none, none, none, none, none, none, none,
  none, some w16835, none, some w14354, none, none, none, none, none, none, none, none,
  none, none, some w12362, none, none, none, none, none, none, none, none, none,
  none, some w10996, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11915, some w3585, some w13709, some w3339, some w10647, some w10667, some w16386, some w10799,
  none, none, some w16094, some w71, some w3584, some w9598, some w3338, some w13782, some w10666, some w13878, some w10798, none,
  none, none, some w307, some w13684, some w13710, some w2515, some w13787, some w13811, none, some w5435, none, none,
  none, none, some w16114, some w16127, some w1914, some w9635, some w9659, some w10698, none, none, none, none,
  none, none, some w16128, some w8844, some w7582, some w16315, some w8206, some w8941, none, none, none, none,
  none, none, none, none, none, none, some w16553, none, none, none, none, none,
  none, none, some w16270, some w16301, some w8205, some w10801, none, none, none, none, none, none,
  none, none, some w16302, some w8884, some w14017, none, none, none, none, none, none, none,
  none, none, none, some w16532, none, none, none, none, none, none, none, none,
  none, none, some w10800, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8773, none, none,
  some w5932, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w34446
]
private def group11_pathWords30 : PathTable 11 := ⟨#[
  0, 182411613745, 233347512865, 298089816865, 363335137825, 435025322785, 517884754465, 582660481825, 0, 719562564385, 775651998241, 0,
  0, 0, 298089816850, 0, 435025322770, 0, 582660481810, 0, 719562564370, 774544857650, 0, 0,
  0, 298089816595, 0, 435025322515, 0, 589574939155, 0, 0, 774544857635, 0, 0, 0,
  0, 370192054420, 0, 517981943380, 0, 654884025940, 0, 0, 0, 0, 0, 0,
  0, 425514731845, 0, 581482752325, 0, 696110254405, 775652254565, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 775652254006, 0, 0, 0, 0, 0, 0,
  0, 589574640295, 0, 696110107015, 774540274055, 0, 0, 0, 0, 0, 0, 0,
  0, 637101222520, 0, 775679981176, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 774540273545, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 775651995946, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19737754145, 22708445985, 27189082657, 32367797025, 36848417313, 39819125537, 44972660273, 48478249761,
  0, 0, 14584219554, 18630613554, 22708445970, 27189082674, 32367797010, 36416280114, 39819125522, 44972660274, 48478249746, 0,
  0, 0, 18630613539, 22708462099, 27189082659, 31764095507, 36848433699, 39819125267, 0, 48409059859, 0, 0,
  0, 0, 23138564244, 26594670740, 32373880404, 36408735316, 40930260564, 43506890900, 0, 0, 0, 0,
  0, 0, 26619644229, 31726938437, 36342769989, 40930251621, 43543660869, 48479998821, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 48478265910, 0, 0, 0, 0, 0,
  0, 0, 36848415399, 39818826407, 43543513479, 48479998823, 0, 0, 0, 0, 0, 0,
  0, 0, 39818832504, 43506881688, 48480007800, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 48408799113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48478249770, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2303025953, 0, 0,
  3025549857, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 3030005368
]⟩

private def group11_seed30 : TriangleEightLiftSeed :=
  {
    report := ⟨303914168635911, group11_pathWords30, 3, [0, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords30.checked 303914168635911 = true from checked_of_cells (cells := group11_pathCells30) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells31 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w562, none, some w6779, none, some w61, some w1001, none,
  none, none, some w19, none, none, none, none, none, none, some w315, none, none,
  none, none, none, some w648, none, some w6344, none, some w30, none, none, none, none,
  none, some w45, some w3786, some w7684, some w22385, some w760, some w494, none, none, none, none, none,
  none, some w40, none, some w819, none, none, some w514, none, none, none, none, none,
  none, some w42, none, none, none, some w548, none, none, none, none, none, none,
  none, some w43, none, some w984, some w22916, none, none, none, none, none, none, none,
  none, some w46, none, some w2424, none, none, none, none, none, none, none, none,
  none, some w49, some w2954, none, none, none, none, none, none, none, none, none,
  none, some w4949, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, some w3214, some w7572, some w21001, some w754, some w435, some w4263,
  none, none, some w48, some w71, some w33, some w3213, some w7571, some w21000, some w759, some w438, some w4711, none,
  none, none, none, none, some w1237, some w826, some w8169, some w36, some w102, some w766, none, none,
  none, none, some w95, some w57, some w5662, some w784, some w500, some w718, none, none, none, none,
  none, none, some w99, some w1056, some w1426, none, none, some w6308, none, none, none, none,
  none, none, some w101, some w55, none, none, some w729, none, none, none, none, none,
  none, none, some w105, some w60, some w1681, some w2781, none, none, none, none, none, none,
  none, none, some w106, some w58, some w2780, none, none, none, none, none, none, none,
  none, none, some w98, some w9752, none, none, none, none, none, none, none, none,
  none, none, some w21633, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7035, none, none,
  some w13609, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11865
]
private def group11_pathWords31 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0, 728121033265, 774544857649, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 774544857650, 0, 0,
  0, 0, 0, 444690940435, 0, 581593022995, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 444690936100, 517918568740, 581593018660, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  0, 444690797125, 0, 581592879685, 0, 0, 773692426085, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 773651601526, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 700386208135, 773651278183, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 773651584632, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 773651261321, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 773686982810, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793183521, 32369910561, 36349563681, 40926290721, 45507564321, 48409191201,
  0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32369910546, 36349563666, 40926290706, 45507564306, 48409191186, 0,
  0, 0, 0, 0, 27793183779, 32369885715, 36349563939, 40926265875, 45507564579, 48409053603, 0, 0,
  0, 0, 23211909924, 27793174820, 32369881380, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 0, 27793175109, 31837065797, 36349555269, 0, 0, 48353225061, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 48355776630, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43793082759, 48353224039, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 48353203832, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 48353224041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48353203866, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2271585057, 0, 0,
  3025574449, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 3022214776
]⟩

private def group11_seed31 : TriangleEightLiftSeed :=
  {
    report := ⟨300484637246231, group11_pathWords31, 3, [0, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords31.checked 300484637246231 = true from checked_of_cells (cells := group11_pathCells31) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells32 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w670, none, none, none, none, some w641, some w9067, none,
  none, none, some w19, some w669, none, none, none, none, none, some w9066, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, none, none, none, some w4741, none, none, none, none,
  none, some w40, some w8999, some w819, none, none, none, none, none, none, none, none,
  none, some w42, none, none, none, some w5192, none, none, none, none, none, none,
  none, some w43, some w1193, some w7708, some w17036, none, none, none, none, none, none, none,
  none, some w46, some w498, some w17037, none, none, none, none, none, none, none, none,
  none, some w49, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w496, some w480, some w380, some w3898, none, some w1720, none, some w108, some w64, some w21734,
  none, none, some w48, some w389, some w3897, none, none, none, none, some w817, some w21733, none,
  none, none, none, none, none, some w826, none, some w36, some w1137, some w4486, none, none,
  none, none, some w520, some w57, some w8854, some w1061, none, none, some w16576, none, none, none,
  none, none, some w585, some w20868, some w5958, none, none, none, none, none, none, none,
  none, none, some w861, some w55, none, none, some w7653, none, none, none, none, none,
  none, none, some w900, some w60, some w569, some w21725, none, none, none, none, none, none,
  none, none, some w1014, some w5429, some w21723, none, none, none, none, none, none, none,
  none, none, some w1047, some w3776, none, none, none, none, none, none, none, none,
  none, none, some w10805, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11811, some w11819, some w15905, none, none, none, none, none, none,
  none, none, none, some w11820, some w20197, none, none, none, none, none, none, none,
  none, none, none, some w7042
]
private def group11_pathWords32 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 0, 0, 702637560865, 778571387681, 0,
  0, 0, 298089816850, 362514326290, 0, 0, 0, 0, 0, 778571387666, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 779126124836, 0, 0, 0, 0,
  0, 444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 778497661046, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249428615, 726673938055, 778497661031, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 726673938040, 778497665384, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32369885745, 0, 40926265905, 45507564577, 48660779809,
  0, 0, 15729124674, 18630611730, 22657143570, 0, 0, 0, 0, 43914847554, 48660779794, 0,
  0, 0, 0, 0, 0, 32369885715, 0, 40926265875, 45506445843, 48660711843, 0, 0,
  0, 0, 23211880740, 27793174820, 32323023140, 36349554980, 0, 0, 48696471844, 0, 0, 0,
  0, 0, 27792708165, 32322556485, 36349088325, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936710, 36946650198, 0, 0, 48656259190, 0, 0, 0, 0, 0,
  0, 0, 36946650215, 41390589287, 45417121127, 48656259175, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 45417121128, 48656103784, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 48691811241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48660711738, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301699175, 2586911847, 2838570087, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2586911848, 2838570088, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2735883625
]⟩

private def group11_seed32 : TriangleEightLiftSeed :=
  {
    report := ⟨580861243187735, group11_pathWords32, 3, [6, 7, 8, 9]⟩,
    ears := ⟨#[]⟩,
    edges := 17,
    validPaths := (show group11_pathWords32.checked 580861243187735 = true from checked_of_cells (cells := group11_pathCells32) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells33 : List (Option (WordWitness 11)) := [
  none, some w4497, some w32, some w3485, some w41574, some w7675, some w497, some w538, some w6013, some w14258, some w5752, none,
  none, none, some w3484, none, some w7674, none, some w537, none, some w14257, some w23042, none, none,
  none, none, none, some w648, none, some w9004, none, some w30, some w4110, none, none, none,
  none, some w4498, none, some w4501, none, some w760, none, some w405, none, none, none, none,
  none, some w40, none, some w22343, none, some w478, some w487, none, none, none, none, none,
  none, some w4278, none, none, none, none, none, none, none, none, none, none,
  none, some w4503, none, some w22717, some w14375, none, none, none, none, none, none, none,
  none, some w4506, none, some w17061, none, none, none, none, none, none, none, none,
  none, some w4513, none, none, none, none, none, none, none, none, none, none,
  none, some w3637, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5393, some w3585, some w1197, some w3339, some w593, some w754, some w64, some w3612,
  none, none, some w48, some w3748, some w3584, some w11940, some w3338, some w1096, some w759, some w13877, some w3611, none,
  none, none, none, some w676, some w1237, some w727, some w13777, some w36, some w102, some w3479, none, none,
  none, none, some w4676, some w57, some w5125, some w4899, some w1171, some w493, some w668, none, none, none,
  none, none, some w99, some w54, some w20976, some w486, some w856, some w40281, none, none, none, none,
  none, none, some w5667, some w4691, none, some w1222, none, none, none, none, none, none,
  none, none, some w5675, some w4470, some w21375, some w21752, none, none, none, none, none, none,
  none, none, some w5689, some w4476, some w16590, none, none, none, none, none, none, none,
  none, none, some w5971, some w14032, none, none, none, none, none, none, none, none,
  none, none, some w5162, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6610,
  some w20397, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1114
]
private def group11_pathWords33 : PathTable 11 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 387460928545, 444684673825, 517983327265, 581519909665, 654818563105, 709903213345, 783707427873, 0,
  0, 0, 299196965650, 0, 444684673810, 0, 581519909650, 0, 709903213330, 783707036210, 0, 0,
  0, 0, 0, 444690940435, 0, 581526176275, 0, 728121033235, 783707427875, 0, 0, 0,
  0, 389104939300, 0, 517985415460, 0, 654820651300, 0, 783707418916, 0, 0, 0, 0,
  0, 444690797125, 0, 581482727845, 0, 728120889925, 783707419205, 0, 0, 0, 0, 0,
  0, 517985280310, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591183090535, 0, 710331746695, 783197292935, 0, 0, 0, 0, 0, 0, 0,
  0, 662836426360, 0, 783197217944, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 709778171785, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 783707021626, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810353, 22708445985, 27793183777, 32367797025, 36946990113, 40926290721, 45507564577, 48943964961,
  0, 0, 15729124674, 18699810354, 22708445970, 27792792114, 32367797010, 36344994354, 40926290706, 44368950834, 48943964946, 0,
  0, 0, 0, 23211885075, 27793183779, 32374080019, 36345386019, 40926265875, 45507564579, 48981688851, 0, 0,
  0, 0, 24319058724, 27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 48981713700, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36342745509, 40926122565, 45507555909, 48906783141, 0, 0, 0, 0,
  0, 0, 32374080054, 36948943158, 0, 43774154870, 0, 0, 0, 0, 0, 0,
  0, 0, 36948943719, 41427276647, 44395809159, 48906783111, 0, 0, 0, 0, 0, 0,
  0, 0, 41427285624, 44361135736, 48949830808, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 44361279369, 48949826121, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48981688890, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2839896865,
  3057275937, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3058966842
]⟩

private def group11_seed33 : TriangleEightLiftSeed :=
  {
    report := ⟨1144903124931095, group11_pathWords33, 3, [0, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords33.checked 1144903124931095 = true from checked_of_cells (cells := group11_pathCells33) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells34 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w1041, none, some w7692, none, some w61, some w12386, none,
  none, none, some w19, none, none, none, none, none, none, some w12385, none, none,
  none, none, none, some w648, none, some w6344, none, some w30, some w4524, none, none, none,
  none, some w45, some w6770, some w7684, some w42784, some w760, none, some w405, none, none, none, none,
  none, some w40, none, some w819, none, none, some w487, none, none, none, none, none,
  none, some w42, none, none, some w1065, none, none, none, none, none, none, none,
  none, some w43, none, some w984, some w660, none, none, none, none, none, none, none,
  none, some w46, some w16883, some w587, none, none, none, none, none, none, none, none,
  none, some w49, none, none, none, none, none, none, none, none, none, none,
  none, some w9072, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, some w6643, some w7572, some w37015, some w754, some w64, some w375,
  none, none, some w48, some w71, some w33, some w6642, some w7571, some w37014, some w759, none, some w409, none,
  none, none, none, none, some w854, some w826, some w13780, some w36, some w102, some w21818, none, none,
  none, none, some w95, some w57, some w36357, some w784, some w1171, none, some w40447, none, none, none,
  none, none, some w99, some w1056, some w1426, none, none, some w7163, none, none, none, none,
  none, none, some w101, some w55, none, some w1638, none, none, none, none, none, none,
  none, none, some w105, some w60, some w16355, none, none, none, none, none, none, none,
  none, none, some w106, some w58, some w1138, none, none, none, none, none, none, none,
  none, none, some w98, some w736, none, none, none, none, none, none, none, none,
  none, none, some w40446, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7035, none, some w6239,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1082
]
private def group11_pathWords34 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581593023025, 0, 728121033265, 783707120417, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 783707120402, 0, 0,
  0, 0, 0, 444690940435, 0, 581593022995, 0, 728121033235, 783707095571, 0, 0, 0,
  0, 371390558500, 444686020900, 517918568740, 581588103460, 654820651300, 0, 783707418916, 0, 0, 0, 0,
  0, 444690797125, 0, 581592879685, 0, 0, 783707419205, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 700386220150, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 700386208135, 783095671175, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 700386219640, 783095511704, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 783707095610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27792876321, 32369910561, 36349256481, 40926290721, 45507564577, 48981713697,
  0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 32369910546, 36349256466, 40926290706, 0, 48981713682, 0,
  0, 0, 0, 0, 27792851475, 32369885715, 36349231635, 40926265875, 45507564579, 49017078291, 0, 0,
  0, 0, 23211909924, 27793174820, 31832289572, 36345360676, 40926290724, 0, 49012158756, 0, 0, 0,
  0, 0, 27793175109, 31837065797, 36349555269, 0, 0, 49016934981, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774138727, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 48943479448, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 48943469481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49011761466, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2271585057, 0, 2841985585,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2737067640
]⟩

private def group11_seed34 : TriangleEightLiftSeed :=
  {
    report := ⟨1144913862345239, group11_pathWords34, 3, [0, 7, 9]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords34.checked 1144913862345239 = true from checked_of_cells (cells := group11_pathCells34) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells35 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w497, none, some w14236, some w61, some w45622, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, some w844, none, none, none, some w5472, none, none, none, none,
  none, some w40, none, none, none, some w478, some w487, none, none, none, none, none,
  none, some w42, none, some w949, none, none, none, none, none, none, none, none,
  none, some w43, none, some w14269, some w660, none, none, none, none, none, none, none,
  none, some w46, none, some w587, none, none, none, none, none, none, none, none,
  none, some w49, some w7746, none, none, none, none, none, none, none, none, none,
  none, some w3802, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, some w13703, some w935, some w593, some w108, some w64, some w6319,
  none, none, some w48, some w71, some w33, none, some w947, none, some w13843, none, some w6733, none,
  none, none, none, none, none, none, none, some w36, some w102, some w4266, none, none,
  none, none, some w95, some w1019, some w1306, none, none, some w13892, some w7656, none, none, none,
  none, none, some w99, some w54, none, some w486, some w856, none, none, none, none, none,
  none, none, some w101, some w55, some w1808, some w13890, none, none, none, none, none, none,
  none, none, some w105, some w13813, some w13891, some w40278, none, none, none, none, none, none,
  none, none, some w106, some w58, some w1138, none, none, none, none, none, none, none,
  none, none, some w98, some w40279, none, none, none, none, none, none, none, none,
  none, none, some w6320, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7040, some w20215,
  some w8122, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2059, some w34534, none, none, none, none, none, none, none,
  none, none, none, some w1114
]
private def group11_pathWords35 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662338819105, 728121033265, 782667109409, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 508292641060, 0, 0, 0, 783170548004, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 728120889925, 783707419205, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 662249429110, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 728085173095, 783095671175, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 783095511704, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 783702827945, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 783702827322, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 26752865313, 31768290081, 36946990113, 40926265905, 45507564577, 48948159265,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066, 0, 41396176194, 0, 48948159250, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45507564579, 48981426707, 0, 0,
  0, 0, 23211909924, 27256303908, 31768290084, 0, 0, 45505458468, 48948159268, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41391773814, 45505323318, 0, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 40890405735, 45505323879, 48906782087, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 48943479448, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 48906782089, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48981426746, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2587251745, 2844091169,
  3061339169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2735883657, 3056747913, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3058966842
]⟩

private def group11_seed35 : TriangleEightLiftSeed :=
  {
    report := ⟨1143801499374103, group11_pathWords35, 3, [0, 8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group11_pathWords35.checked 1143801499374103 = true from checked_of_cells (cells := group11_pathCells35) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells36 : List (Option (WordWitness 11)) := [
  none, some w41049, some w41075, some w20, none, none, some w4500, some w2196, some w4285, some w164, some w45669, none,
  none, none, some w19, none, none, none, some w2195, none, some w163, none, none, none,
  none, some w14125, none, none, none, none, none, none, none, none, none, none,
  none, some w41496, none, none, none, some w534, none, some w45779, none, none, none, none,
  none, some w41988, none, none, none, none, some w45780, none, none, none, none, none,
  none, some w42587, none, some w43960, none, none, none, none, none, none, none, none,
  none, none, none, some w3499, some w45664, none, none, none, none, none, none, none,
  none, some w43959, none, none, none, none, none, none, none, none, none, none,
  none, some w44454, some w45663, none, none, none, none, none, none, none, none, none,
  none, some w45657, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w13672, some w29, some w35705, none, some w10659, some w171, some w8893, some w375,
  none, none, some w35060, some w71, some w33, none, some w5658, some w3106, some w177, some w316, some w409, none,
  none, none, some w13673, some w13695, none, none, none, none, none, some w21812, none, none,
  none, none, some w35521, some w36043, none, some w16236, some w999, some w737, some w40442, none, none, none,
  none, none, some w36044, some w36754, none, some w38206, none, some w10810, none, none, none, none,
  none, none, some w36755, none, some w38207, some w38738, none, none, none, none, none, none,
  none, none, none, some w7596, some w4478, some w10809, none, none, none, none, none, none,
  none, none, some w38205, some w38733, none, none, none, none, none, none, none, none,
  none, none, some w38734, some w12150, none, none, none, none, none, none, none, none,
  none, none, some w40326, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4869, none, none, none, none, some w5637, none,
  some w20426, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w33611, none, some w34602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w20402
]
private def group11_pathWords36 : PathTable 11 := ⟨#[
  0, 174390137905, 224789174305, 298089816865, 0, 0, 508219267105, 591218950945, 662303045665, 728121033505, 783097165857, 0,
  0, 0, 298089816850, 0, 0, 0, 591218950930, 0, 728121033490, 0, 0, 0,
  0, 298091905555, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 371423977780, 0, 0, 0, 662249698900, 0, 783740838196, 0, 0, 0, 0,
  0, 445225505605, 0, 0, 0, 0, 783740838725, 0, 0, 0, 0, 0,
  0, 526538323030, 0, 663440405590, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 728031774055, 783096646055, 0, 0, 0, 0, 0, 0, 0,
  0, 663410192680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 718958432905, 783096645545, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 783096555642, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 23211909921, 27182921761, 0, 36951184433, 40926266145, 43827755041, 48981713697,
  0, 0, 14049323394, 18630613554, 23211909906, 0, 31763704194, 36951184434, 40926266130, 45507564594, 48981713682, 0,
  0, 0, 18630744099, 23213998611, 0, 0, 0, 0, 0, 48983802387, 0, 0,
  0, 0, 23213998644, 27826594100, 0, 34917217876, 41392043604, 43774408276, 48983802420, 0, 0, 0,
  0, 0, 27826594629, 32908645189, 0, 41465025349, 0, 48981218117, 0, 0, 0, 0,
  0, 0, 32908653654, 0, 41465033814, 44965114966, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40837006695, 45502121319, 48943534727, 0, 0, 0, 0, 0, 0,
  0, 0, 41463137064, 44934902056, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 44934902409, 48943534729, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48943540346, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0, 0, 2557891633, 0,
  3061487649, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2591564084, 0, 3061326132, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 3058971273
]⟩

private def group11_seed36 : TriangleEightLiftSeed :=
  {
    report := ⟨1148199516520999, group11_pathWords36, 3, [0, 3, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords36.checked 1148199516520999 = true from checked_of_cells (cells := group11_pathCells36) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells37 : List (Option (WordWitness 11)) := [
  none, some w41031, some w32, some w41230, none, some w9821, none, some w14200, none, some w61, some w23054, none,
  none, none, some w41229, none, some w9820, none, some w14199, none, none, some w23023, none, none,
  none, none, none, some w8296, none, some w803, none, some w30, some w23055, none, none, none,
  none, some w45, none, some w844, none, some w9845, none, some w23029, none, none, none, none,
  none, some w40, none, some w14197, none, some w1034, some w487, none, none, none, none, none,
  none, some w42, none, some w925, none, none, none, none, none, none, none, none,
  none, some w43, none, some w8329, some w660, none, none, none, none, none, none, none,
  none, some w43355, none, some w23050, none, none, none, none, none, none, none, none,
  none, some w49, some w45698, none, none, none, none, none, none, none, none, none,
  none, some w3802, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w35330, some w20630, some w10599, some w710, some w1365, some w10667, some w64, some w21784,
  none, none, some w48, some w35331, some w20629, some w9598, some w709, some w13788, some w10666, none, some w21783, none,
  none, none, none, some w676, some w10600, some w8164, some w1257, some w36, some w102, some w4266, none, none,
  none, none, some w95, some w9599, some w1306, some w8165, some w10674, none, some w21785, none, none, none,
  none, none, some w99, some w54, some w13786, some w1155, some w1440, some w3613, none, none, none, none,
  none, none, some w101, some w948, some w1382, some w8888, none, none, none, none, none, none,
  none, none, some w105, some w60, some w12028, some w5161, none, none, none, none, none, none,
  none, none, some w37643, some w58, some w21809, none, none, none, none, none, none, none,
  none, none, some w98, some w21808, none, none, none, none, none, none, none, none,
  none, none, some w6320, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w13520, none, none,
  some w8122, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w34626
]
private def group11_pathWords37 : PathTable 11 := ⟨#[
  0, 157174626865, 251665994785, 315770774305, 0, 435025322785, 0, 589574939425, 0, 728121033265, 783740851233, 0,
  0, 0, 315770774290, 0, 435025322770, 0, 589574939410, 0, 0, 783103326770, 0, 0,
  0, 0, 0, 445225714195, 0, 591218950675, 0, 728121033235, 783740851235, 0, 0, 0,
  0, 371390558500, 0, 508292641060, 0, 654285877540, 0, 783168450852, 0, 0, 0, 0,
  0, 444690797125, 0, 589519103845, 0, 700386477925, 783707419205, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 654885069910, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 700386477415, 783095671175, 0, 0, 0, 0, 0, 0, 0,
  0, 636212639320, 0, 783734088792, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 783168451145, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 783702827322, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19735673393, 22708462369, 27826607137, 31764095777, 36951184417, 39819125537, 45507564577, 48948028193,
  0, 0, 15729124674, 19735673394, 22708462354, 27189082674, 31764095762, 36848433714, 39819125522, 0, 48948028178, 0,
  0, 0, 0, 23211885075, 27826607139, 32908853779, 36951184419, 40926265875, 45507564579, 48981426707, 0, 0,
  0, 0, 23211909924, 27254206756, 31768290084, 35810586916, 40892867364, 0, 48948028196, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36845102949, 40930316869, 43793352549, 48983380549, 0, 0, 0, 0,
  0, 0, 32373941334, 36409779286, 40930321494, 43774154838, 0, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43793352039, 48943469479, 0, 0, 0, 0, 0, 0,
  0, 0, 39765833304, 43774137976, 48983385176, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 48983380553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48981426746, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2238161697, 0, 0,
  3061339169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 3061486680
]⟩

private def group11_seed37 : TriangleEightLiftSeed :=
  {
    report := ⟨1148201693364759, group11_pathWords37, 3, [0, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords37.checked 1148201693364759 = true from checked_of_cells (cells := group11_pathCells37) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells38 : List (Option (WordWitness 11)) := [
  none, some w8278, some w32, some w8283, none, some w682, none, some w42978, none, some w61, some w7236, none,
  none, none, some w8282, none, some w681, none, some w42977, none, none, some w3801, none, none,
  none, none, none, none, none, some w803, none, some w30, none, none, none, none,
  none, some w8288, none, none, none, none, none, some w45785, none, none, none, none,
  none, some w8297, none, some w8309, none, some w8327, some w45786, none, none, none, none, none,
  none, some w42, none, some w925, none, none, none, none, none, none, none, none,
  none, some w43, none, some w984, some w660, none, none, none, none, none, none, none,
  none, some w46, none, some w45789, none, none, none, none, none, none, none, none,
  none, some w49, some w6810, none, none, none, none, none, none, none, none, none,
  none, some w23056, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w13674, some w8826, some w2271, some w8150, some w1365, some w37661, some w64, some w9771,
  none, none, some w48, some w9585, some w8825, some w1136, some w8149, some w37228, some w37660, none, some w9770, none,
  none, none, none, some w8130, none, some w826, some w1257, some w36, some w102, some w40448, none, none,
  none, none, some w8827, some w8148, none, some w8173, none, none, some w40449, none, none, none,
  none, none, some w8840, some w1056, some w8860, some w8186, some w12027, some w3613, none, none, none, none,
  none, none, some w101, some w948, some w1382, some w10704, none, none, none, none, none, none,
  none, none, some w105, some w60, some w1681, some w21816, none, none, none, none, none, none,
  none, none, some w106, some w58, some w40451, none, none, none, none, none, none, none,
  none, none, some w98, some w736, none, none, none, none, none, none, none, none,
  none, none, some w21814, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w20096, none, none,
  some w34628, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w34562
]
private def group11_pathWords38 : PathTable 11 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 434991899425, 0, 590109713185, 0, 728121033265, 783101237809, 0,
  0, 0, 298123240210, 0, 434991899410, 0, 590109713170, 0, 0, 783101237810, 0, 0,
  0, 0, 0, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0,
  0, 371925332260, 0, 0, 0, 0, 0, 784242192676, 0, 0, 0, 0,
  0, 453247177285, 0, 590149259845, 0, 700386347365, 784242192965, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 654885069910, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 700386208135, 783095671175, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 784270959736, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 783095670665, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 784241795386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632702513, 23245333281, 27186993713, 31229322017, 36951184417, 40353899297, 45507564577, 48943833889,
  0, 0, 15729124674, 18632702514, 23245333266, 27186993714, 31229322002, 36881857074, 40353899282, 0, 48943833874, 0,
  0, 0, 0, 23245308435, 0, 32369885715, 36951184419, 40926265875, 45507564579, 49015112211, 0, 0,
  0, 0, 23245333284, 28327948580, 0, 36884328740, 0, 0, 49015137060, 0, 0, 0,
  0, 0, 28327948869, 31837065797, 36884329029, 40393445957, 43793221989, 48983380549, 0, 0, 0, 0,
  0, 0, 32373941334, 36409779286, 40930321494, 43774146710, 0, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43793082759, 49016934983, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 49016939640, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 48943469481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49015112250, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2305270561, 0, 0,
  3063444513, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 3058989720
]⟩

private def group11_seed38 : TriangleEightLiftSeed :=
  {
    report := ⟨1148208102523415, group11_pathWords38, 3, [0, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords38.checked 1148208102523415 = true from checked_of_cells (cells := group11_pathCells38) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells39 : List (Option (WordWitness 11)) := [
  none, some w304, some w41082, some w41237, some w6764, some w42047, some w42248, none, none, some w164, some w1758, none,
  none, none, none, none, none, none, none, none, some w163, none, none, none,
  none, some w41236, some w5173, some w42046, some w42249, none, none, none, some w1248, none, none, none,
  none, some w334, none, some w5177, none, none, none, some w14372, none, none, none, none,
  none, some w323, some w6774, some w6780, some w43759, some w44101, some w2483, none, none, none, none, none,
  none, some w327, none, some w5181, none, some w9918, none, none, none, none, none, none,
  none, some w332, some w43758, some w44098, some w9920, none, none, none, none, none, none, none,
  none, some w43741, none, some w2794, none, none, none, none, none, none, none, none,
  none, some w44099, some w14378, none, none, none, none, none, none, none, none, none,
  none, some w14377, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w394, none, some w8875, none, some w39951, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w391, none, some w3112, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3233, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8769, none, some w33566, none, some w34357, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10499, none, some w13604, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7052
]
private def group11_pathWords39 : PathTable 11 := ⟨#[
  0, 182946518065, 226397559329, 323826065969, 363838609953, 460728148529, 509831846433, 0, 0, 728121033505, 774544857633, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 728121033490, 0, 0, 0,
  0, 323826065939, 363838609955, 460728148499, 509831846435, 0, 0, 0, 774544857635, 0, 0, 0,
  0, 371390554420, 0, 508292636980, 0, 0, 0, 783170543924, 0, 0, 0, 0,
  0, 444690731845, 517982079845, 591129693029, 662017107845, 696108410757, 783707415365, 0, 0, 0, 0, 0,
  0, 517981942870, 0, 661982042230, 0, 773918988374, 0, 0, 0, 0, 0, 0,
  0, 591129691495, 662017107335, 696108410247, 773944083815, 0, 0, 0, 0, 0, 0, 0,
  0, 661982066264, 0, 783096556184, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696108410249, 783702831785, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 783702831402, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871429, 0, 41373879141, 0, 48369936773, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 41373877607, 0, 48369936775, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 48943534761, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367493, 0, 2586004325, 0, 3023219077, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586002791, 0, 3023219079, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 3058971305
]⟩

private def group11_seed39 : TriangleEightLiftSeed :=
  {
    report := ⟨1425139037127207, group11_pathWords39, 2, [4, 6, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 17,
    validPaths := (show group11_pathWords39.checked 1425139037127207 = true from checked_of_cells (cells := group11_pathCells39) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells40 : List (Option (WordWitness 11)) := [
  none, some w4497, some w32, some w3485, none, some w1041, some w497, some w7692, some w6013, some w61, some w3374, none,
  none, none, some w3484, none, none, none, none, none, none, none, none, none,
  none, none, none, some w648, none, some w6344, none, some w30, some w23106, none, none, none,
  none, some w4498, none, some w4501, none, some w760, none, some w11013, none, none, none, none,
  none, some w40, none, some w819, none, some w478, some w7245, none, none, none, none, none,
  none, some w4278, none, none, none, some w11011, none, none, none, none, none, none,
  none, some w4503, none, some w22715, some w11012, none, none, none, none, none, none, none,
  none, some w4506, none, none, none, none, none, none, none, none, none, none,
  none, some w4513, some w1007, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5393, some w3753, some w1197, some w4457, some w593, some w754, some w64, some w10825,
  none, none, some w48, some w3748, some w3752, none, some w4456, none, some w759, none, some w10824, none,
  none, none, none, none, some w1237, some w826, some w8169, some w36, some w102, some w364, none, none,
  none, none, some w4676, some w57, some w5125, some w4899, some w1171, some w493, some w10826, none, none, none,
  none, none, some w99, some w5122, some w1426, some w486, some w856, some w2578, none, none, none, none,
  none, none, some w5667, some w4691, none, none, some w10823, none, none, none, none, none,
  none, none, some w5675, some w4470, some w21372, none, none, none, none, none, none, none,
  none, none, some w5689, some w4476, none, none, none, none, none, none, none, none,
  none, none, some w5971, none, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w33086, none, none, none, none, none, none,
  some w1735, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10543
]
private def group11_pathWords40 : PathTable 11 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 581593023025, 654818563105, 728121033265, 792861234209, 0,
  0, 0, 299196965650, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 444690940435, 0, 581593022995, 0, 728121033235, 792263808035, 0, 0, 0,
  0, 389104939300, 0, 517985415460, 0, 654820651300, 0, 792863322404, 0, 0, 0, 0,
  0, 444690797125, 0, 581592879685, 0, 728120889925, 792263799365, 0, 0, 0, 0, 0,
  0, 517985280310, 0, 0, 0, 792863187254, 0, 0, 0, 0, 0, 0,
  0, 591183090535, 0, 709778172295, 792863187815, 0, 0, 0, 0, 0, 0, 0,
  0, 662836426360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 709778171785, 792259208105, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810353, 24319058721, 27793183777, 32374088481, 36946990113, 40926290721, 45507564577, 49553957665,
  0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466, 0, 40926290706, 0, 49553957650, 0,
  0, 0, 0, 0, 27793183779, 32369885715, 36349563939, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 24319058724, 27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 49553957668, 0, 0, 0,
  0, 0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 49516057157, 0, 0, 0, 0,
  0, 0, 32374080054, 36948943158, 0, 0, 49553949238, 0, 0, 0, 0, 0,
  0, 0, 36948943719, 41427276647, 44361279879, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 41427285624, 44361135736, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 44361279369, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168728865, 0, 0, 0, 0, 0, 0,
  3094762529, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 3094753572
]⟩

private def group11_seed40 : TriangleEightLiftSeed :=
  {
    report := ⟨4522609287909911, group11_pathWords40, 3, [0, 3, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords40.checked 4522609287909911 = true from checked_of_cells (cells := group11_pathCells40) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells41 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w22206, some w2646, none, none, some w61, some w3947, none,
  none, none, some w19, none, some w22205, some w2645, none, none, none, some w3946, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, some w3486, some w22321, some w912, none, none, some w7244, none, none, none, none,
  none, some w40, none, none, none, none, none, none, none, none, none, none,
  none, some w42, none, some w4505, some w1065, some w447, none, none, none, none, none, none,
  none, some w43, some w4284, none, some w544, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w1007, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4882, some w4671, some w3896, some w29, some w3590, some w20930, some w827, some w108, some w64, some w1179,
  none, none, some w48, some w4049, some w33, some w3589, some w20929, some w836, none, none, some w9784, none,
  none, none, none, none, some w854, none, none, some w36, some w4257, some w364, none, none,
  none, none, some w4677, some w57, some w1060, some w21118, none, none, none, none, none, none,
  none, none, some w99, some w54, none, none, none, some w561, none, none, none, none,
  none, none, some w101, some w55, none, some w1638, some w732, none, none, none, none, none,
  none, none, some w105, some w60, some w1428, some w1258, none, none, none, none, none, none,
  none, none, some w106, some w58, some w1317, none, none, none, none, none, none, none,
  none, none, some w98, none, none, none, none, none, none, none, none, none,
  none, none, some w4267, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1178
]
private def group11_pathWords41 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444719538977, 508341887777, 0, 0, 728121033265, 792259568417, 0,
  0, 0, 298089816850, 0, 444719538962, 508341887762, 0, 0, 0, 792259568402, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 436888809764, 518442856740, 581525188900, 0, 0, 792259568420, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 662268393590, 700386220150, 792860894294, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249429895, 0, 792860968295, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 792259208105, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9759660593, 15729382433, 18715616033, 23211909921, 27305550625, 32402678561, 36345324321, 40926265905, 45507564577, 49516200497,
  0, 0, 15729124674, 18715616018, 23211909906, 27305550610, 32402678546, 36345324306, 0, 0, 49516223026, 0,
  0, 0, 0, 0, 27792851475, 0, 0, 40926265875, 45511688723, 49516200467, 0, 0,
  0, 0, 24571949348, 27793174820, 31769375012, 37406519588, 0, 0, 0, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 0, 0, 49553805893, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 43793094774, 49553810518, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774138759, 48656263559, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 48656104088, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49548632378, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441
]⟩

private def group11_seed41 : TriangleEightLiftSeed :=
  {
    report := ⟨5084455434732055, group11_pathWords41, 3, [0, 5]⟩,
    ears := ⟨#[]⟩,
    edges := 22,
    validPaths := (show group11_pathWords41.checked 5084455434732055 = true from checked_of_cells (cells := group11_pathCells41) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells42 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, some w924, none, some w641, some w470, none,
  none, none, some w19, none, none, none, none, none, none, some w3505, none, none,
  none, none, none, none, none, none, none, some w30, some w4745, none, none, none,
  none, some w45, some w953, none, none, none, some w645, some w3949, none, none, none, none,
  none, some w40, none, none, none, none, some w4111, none, none, none, none, none,
  none, some w42, some w1050, none, none, some w17120, none, none, none, none, none, none,
  none, some w43, none, none, some w2379, none, none, none, none, none, none, none,
  none, some w46, some w498, some w17133, none, none, none, none, none, none, none, none,
  none, some w49, some w4961, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w496, some w480, some w380, some w29, some w934, some w1438, some w6661, some w108, some w64, some w6757,
  none, none, some w48, some w389, some w33, some w933, none, none, none, some w817, some w911, none,
  none, none, some w441, none, none, none, some w922, some w36, some w1063, some w6329, none, none,
  none, none, some w520, some w5655, none, none, none, some w866, some w4496, none, none, none,
  none, none, some w585, some w54, none, none, some w865, some w4719, none, none, none, none,
  none, none, some w647, some w55, some w1408, some w7614, some w2321, none, none, none, none, none,
  none, none, some w899, some w60, some w569, some w16688, none, none, none, none, none, none,
  none, none, some w923, some w5704, some w5167, none, none, none, none, none, none, none,
  none, none, some w1048, some w5168, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7518, some w9516, none, none, some w1962, none, none, none, none,
  none, none, none, some w11810, none, none, some w16064, none, none, none, none, none,
  none, none, none, none, none, some w9573
]
private def group11_pathWords42 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519448625, 0, 702637560865, 801421808673, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 799829091650, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 801421738515, 0, 0, 0,
  0, 371390558500, 435815067940, 0, 0, 0, 700391650900, 799712769620, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 799688722277, 0, 0, 0, 0, 0,
  0, 517982987350, 591146403190, 0, 0, 799688722262, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 801331365223, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 726673938040, 801331365240, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 799688382345, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763634737, 36344965425, 40926265905, 45507564577, 50088858657,
  0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0, 0, 0, 43914847554, 50088863042, 0,
  0, 0, 18630611475, 0, 0, 0, 36344965539, 40926265875, 45507494419, 50088858659, 0, 0,
  0, 0, 23211880740, 27238412580, 0, 0, 0, 43798525524, 49989318228, 0, 0, 0,
  0, 0, 27792708165, 32373936709, 0, 0, 43774478181, 49982048101, 0, 0, 0, 0,
  0, 0, 32366470230, 36946650198, 41390589302, 43774478166, 50083210326, 0, 0, 0, 0, 0,
  0, 0, 36946650199, 41390589287, 45417121127, 50083210327, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589304, 45417121144, 49980523896, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774138249, 49981708169, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022909014, 2301699158, 0, 0, 3123782742, 0, 0, 0, 0,
  0, 0, 0, 2301699159, 0, 0, 3123782743, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 3123856760
]⟩

private def group11_seed42 : TriangleEightLiftSeed :=
  {
    report := ⟨18032301679591959, group11_pathWords42, 3, [5, 6, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 30,
    validPaths := (show group11_pathWords42.checked 18032301679591959 = true from checked_of_cells (cells := group11_pathCells42) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells43 : List (Option (WordWitness 11)) := [
  none, some w41014, none, some w20, none, none, none, none, some w2648, none, some w396, none,
  none, some w41103, some w19, none, some w41920, none, some w42782, some w2647, some w44820, some w395, none, none,
  none, none, none, some w41919, none, some w42781, none, some w44819, some w17147, none, none, none,
  none, none, some w2235, some w42313, none, none, some w2323, some w12414, none, none, none, none,
  none, some w41853, none, none, none, none, some w12416, none, none, none, none, none,
  none, some w42314, none, none, none, some w45545, none, none, none, none, none, none,
  none, some w42943, none, none, none, none, none, none, none, none, none, none,
  none, some w43329, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12415, none, none, none, none, none, none, none, none, none,
  none, some w14361, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2629, some w35131, some w138, some w29, none, none, some w3345, some w10677, none, some w1497,
  none, none, some w1883, some w1835, some w33, some w35950, some w36599, some w3344, some w5679, some w39155, some w12202, none,
  none, none, some w1884, none, some w35951, some w36598, some w37006, none, some w39156, some w14112, none, none,
  none, none, none, some w9609, some w2717, some w37164, none, some w3767, none, none, none, none,
  none, none, some w1806, some w36451, none, none, some w2935, some w14087, none, none, none, none,
  none, none, some w2158, some w37165, none, none, some w16677, none, none, none, none, none,
  none, none, some w2159, some w37585, none, some w40139, none, none, none, none, none, none,
  none, none, some w2190, none, some w12192, none, none, none, none, none, none, none,
  none, none, some w2191, some w12191, none, none, none, none, none, none, none, none,
  none, none, some w12144, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w16002
]
private def group11_pathWords43 : PathTable 11 := ⟨#[
  0, 153198426257, 0, 298089816865, 0, 0, 0, 0, 654820746017, 0, 779126154017, 0,
  0, 252151564562, 298089816850, 0, 444691337522, 0, 581527310642, 654820746002, 735890149682, 779126154002, 0, 0,
  0, 0, 0, 444691337507, 0, 581527310627, 0, 735890149667, 801421807907, 0, 0, 0,
  0, 0, 444690800980, 517831109460, 0, 0, 700643309140, 799695992404, 0, 0, 0, 0,
  0, 444681304757, 0, 0, 0, 0, 799704450917, 0, 0, 0, 0, 0,
  0, 517831109462, 0, 0, 0, 777694910582, 0, 0, 0, 0, 0, 0,
  0, 588716356967, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 623368689272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 799704180617, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 779126116922, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15759472785, 18630613553, 23211909921, 0, 0, 36345455393, 40926296625, 0, 48695384625,
  0, 0, 15729124626, 18630611250, 23211909906, 27793208594, 32374477106, 36345455378, 40926296626, 45993134354, 50088862994, 0,
  0, 0, 18630611235, 0, 27793208595, 32374477091, 36345456915, 0, 45993134355, 50088862995, 0, 0,
  0, 0, 0, 27793174868, 32373940564, 36794772308, 0, 43781748308, 0, 0, 0, 0,
  0, 0, 27793175061, 32364444341, 0, 0, 43790206821, 49980999525, 0, 0, 0, 0,
  0, 0, 32373940566, 36794772310, 0, 0, 49981528182, 0, 0, 0, 0, 0,
  0, 0, 36946711911, 38960543079, 0, 48605931911, 0, 0, 0, 0, 0, 0,
  0, 0, 41391576696, 0, 49981511288, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43789936521, 49980729225, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48695382330, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3043461394
]⟩

private def group11_seed43 : TriangleEightLiftSeed :=
  {
    report := ⟨18595250290311751, group11_pathWords43, 3, [1, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group11_pathWords43.checked 18595250290311751 = true from checked_of_cells (cells := group11_pathCells43) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells44 : List (Option (WordWitness 11)) := [
  none, some w22010, some w22018, some w20, some w9813, some w6005, some w10894, some w538, some w22505, some w22732, some w22971, none,
  none, none, some w19, none, some w6004, none, some w537, none, some w22731, some w315, none, none,
  none, some w190, none, some w16744, none, some w2236, none, none, some w1248, none, none, none,
  none, some w22098, none, some w1566, none, some w16858, none, none, none, none, none, none,
  none, none, none, some w7690, none, some w8323, some w22975, none, none, none, none, none,
  none, some w22270, none, none, none, some w17023, none, none, none, none, none, none,
  none, some w22332, none, some w8322, some w17024, none, none, none, none, none, none, none,
  none, none, none, some w22974, none, none, none, none, none, none, none, none,
  none, some w22670, some w17022, none, none, none, none, none, none, none, none, none,
  none, some w22970, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w20605, some w3585, some w20740, some w3339, some w10647, some w21138, some w21406, some w21704,
  none, none, some w20537, some w71, some w3584, some w7080, some w3338, some w1096, some w21137, some w21407, some w21703, none,
  none, none, some w307, some w217, some w16147, some w2515, some w3218, none, none, some w8257, none, none,
  none, none, some w20661, some w20673, some w1914, some w1964, some w16329, some w16351, none, none, none, none,
  none, none, none, some w8844, some w7582, some w16324, some w8206, some w8941, none, none, none, none,
  none, none, some w20860, some w20954, none, none, some w16546, none, none, none, none, none,
  none, none, some w20955, some w21227, some w8205, some w10801, none, none, none, none, none, none,
  none, none, none, some w8884, some w21707, none, none, none, none, none, none, none,
  none, none, some w21307, some w8252, none, none, none, none, none, none, none, none,
  none, none, some w21705, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6610,
  some w5932, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6614
]
private def group11_pathWords44 : PathTable 11 := ⟨#[
  0, 182877451825, 233947044385, 298089816865, 363335137825, 444617827105, 517884754465, 581519909665, 637139302945, 727015973665, 775649901089, 0,
  0, 0, 298089816850, 0, 444617827090, 0, 581519909650, 0, 727015973650, 774544857650, 0, 0,
  0, 298089816595, 0, 444617826835, 0, 581519909395, 0, 0, 774544857635, 0, 0, 0,
  0, 379940055700, 0, 517981943380, 0, 661982181460, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 581482752325, 0, 696110254405, 775680124805, 0, 0, 0, 0, 0,
  0, 516815462710, 0, 0, 0, 774580609334, 0, 0, 0, 0, 0, 0,
  0, 572466008935, 0, 696110107015, 774580609895, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 775679981144, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696110253385, 774578254505, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 775649898794, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19735656993, 22708445985, 27788614177, 32367797025, 36848417313, 39821206305, 45438498353, 48478118689,
  0, 0, 14621690274, 18630613554, 22708445970, 27788614194, 32367797010, 36344994354, 39821206290, 45438498354, 48478118674, 0,
  0, 0, 18630613539, 23211909651, 27788614179, 31764095507, 36344994339, 0, 0, 48411288083, 0, 0,
  0, 0, 23746259604, 26594678868, 32373880404, 36945606228, 41376184404, 43506890836, 0, 0, 0, 0,
  0, 0, 0, 31726938437, 36342769989, 41373886341, 43543660869, 48479998821, 0, 0, 0, 0,
  0, 0, 32300966454, 35779125558, 0, 0, 48411288118, 0, 0, 0, 0, 0,
  0, 0, 35779126119, 41373885831, 43543513479, 48479998823, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 43506881688, 48480007768, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43543659849, 48408761001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48478118698, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2839896865,
  3025549857, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3025547562
]⟩

private def group11_seed44 : TriangleEightLiftSeed :=
  {
    report := ⟨299516155679239, group11_pathWords44, 3, [0, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords44.checked 299516155679239 = true from checked_of_cells (cells := group11_pathCells44) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells45 : List (Option (WordWitness 11)) := [
  none, some w304, some w346, some w20, some w6002, none, some w3488, some w2196, some w14227, some w164, some w14344, none,
  none, none, some w19, none, none, none, some w2195, none, some w163, some w315, none, none,
  none, some w190, none, none, none, none, none, none, some w1248, none, none, none,
  none, some w334, none, some w552, none, some w5180, none, none, none, none, none, none,
  none, some w323, none, some w14212, none, some w3248, some w2200, none, none, none, none, none,
  none, some w327, none, some w3491, none, some w2106, none, none, none, none, none, none,
  none, some w332, none, none, some w3635, none, none, none, none, none, none, none,
  none, some w335, none, some w9063, none, none, none, none, none, none, none, none,
  none, some w341, some w10987, none, none, none, none, none, none, none, none, none,
  none, some w14341, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4225, some w29, none, none, some w16265, some w171, some w651, some w2577,
  none, none, some w420, some w71, some w33, none, some w4682, some w3106, some w177, some w316, some w2721, none,
  none, none, some w307, some w217, none, some w7573, none, some w21195, none, some w5435, none, none,
  none, none, some w536, some w393, some w1040, some w13799, some w6683, some w3769, none, none, none, none,
  none, none, some w577, some w394, some w13800, some w3467, some w4255, some w2273, none, none, none, none,
  none, none, some w606, some w3594, some w4070, none, some w2576, none, none, none, none, none,
  none, none, some w620, some w391, none, some w3112, none, none, none, none, none, none,
  none, none, some w586, some w361, some w10783, none, none, none, none, none, none, none,
  none, none, some w610, some w13992, none, none, none, none, none, none, none, none,
  none, none, some w13997, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1882, some w15875, none,
  some w20345, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2709, none, some w20340, none, none, none, none, none, none,
  none, none, none, none, some w20342
]
private def group11_pathWords45 : PathTable 11 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 591218950945, 654885279265, 728121033505, 774077183521, 0,
  0, 0, 298089816850, 0, 0, 0, 591218950930, 0, 728121033490, 774544857650, 0, 0,
  0, 298089816595, 0, 0, 0, 0, 0, 0, 774544857635, 0, 0, 0,
  0, 371390554420, 0, 517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  0, 444690731845, 0, 591218742085, 0, 728120824645, 773944084325, 0, 0, 0, 0, 0,
  0, 517981942870, 0, 654884025430, 0, 773918988406, 0, 0, 0, 0, 0, 0,
  0, 591129691495, 0, 0, 774539291015, 0, 0, 0, 0, 0, 0, 0,
  0, 661982041720, 0, 774539131512, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696108017545, 774539290505, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 773918718106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 0, 0, 36409988641, 40926266145, 45507564593, 48409060129,
  0, 0, 14049315234, 18630613554, 23211909906, 0, 32373949794, 36951184434, 40926266130, 45507564594, 48409060114, 0,
  0, 0, 18630613539, 23211909651, 0, 32373892419, 0, 40930272579, 0, 48409059859, 0, 0,
  0, 0, 23211909684, 27793170740, 32373941844, 36951171380, 40930322004, 45507551540, 0, 0, 0, 0,
  0, 0, 27793171269, 32373871429, 36951171909, 40926057285, 45507552069, 48379823973, 0, 0, 0, 0,
  0, 0, 32373879894, 36408734806, 40930260054, 0, 48371505270, 0, 0, 0, 0, 0,
  0, 0, 36945741159, 41373877607, 0, 48369936775, 0, 0, 0, 0, 0, 0,
  0, 0, 41376044664, 43506751096, 48408705656, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43541424009, 48369919881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48371234970, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2271560481, 2587121185, 0,
  3023730209, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2586912376, 0, 3023119992, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 3023202185
]⟩

private def group11_seed45 : TriangleEightLiftSeed :=
  {
    report := ⟨303912021150247, group11_pathWords45, 3, [0, 7, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group11_pathWords45.checked 303912021150247 = true from checked_of_cells (cells := group11_pathCells45) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells46 : List (Option (WordWitness 11)) := [
  none, some w10856, some w9807, some w20, some w41336, some w682, none, some w7689, some w12272, some w7712, some w45515, none,
  none, none, some w19, none, some w681, none, some w7688, none, some w7711, some w315, none, none,
  none, some w190, none, some w3033, none, some w22340, none, none, some w1248, none, none, none,
  none, some w10870, none, some w1566, none, none, none, none, none, none, none, none,
  none, some w10874, none, some w9839, none, some w44108, some w12374, none, none, none, none, none,
  none, none, none, none, none, some w12373, none, none, none, none, none, none,
  none, some w9838, none, none, some w4737, none, none, none, none, none, none, none,
  none, some w9854, none, some w8354, none, none, none, none, none, none, none, none,
  none, some w9861, none, none, none, none, none, none, none, none, none, none,
  none, some w45514, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w35306, some w35429, some w5949, some w8150, some w10625, some w7599, some w12044, some w40106,
  none, none, some w9579, some w71, some w35428, some w1136, some w8149, some w9629, some w7598, some w8223, some w40105, none,
  none, none, some w307, some w20624, some w3458, some w20792, some w20967, none, none, some w9757, none, none,
  none, none, some w10574, some w10583, some w1914, some w1964, none, some w38349, none, none, none, none,
  none, none, some w10584, some w10618, some w10652, some w9661, some w38394, some w14016, none, none, none, none,
  none, none, none, none, none, none, some w12139, none, none, none, none, none,
  none, none, some w10651, some w9660, none, some w14000, none, none, none, none, none, none,
  none, none, some w9662, some w9673, some w8253, none, none, none, none, none, none, none,
  none, none, some w9674, some w8252, none, none, none, none, none, none, none, none,
  none, none, some w40107, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w15837, none, none,
  some w5932, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w34384
]
private def group11_pathWords46 : PathTable 11 := ⟨#[
  0, 182946387505, 233345423905, 298089816865, 362800364065, 434991899425, 0, 580985135905, 654786837025, 728118944545, 775117224481, 0,
  0, 0, 298089816850, 0, 434991899410, 0, 580985135890, 0, 728118944530, 774544857650, 0, 0,
  0, 298089816595, 0, 434991899155, 0, 580985135635, 0, 0, 774544857635, 0, 0, 0,
  0, 370192062580, 0, 517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 425514862405, 0, 591129700165, 0, 696110384965, 775117480805, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 775117480246, 0, 0, 0, 0, 0, 0,
  0, 591129699655, 0, 0, 774540274055, 0, 0, 0, 0, 0, 0, 0,
  0, 661982172280, 0, 774540176024, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696110106505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 775117222186, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19202980385, 22675022625, 27186993697, 31229322017, 36311546401, 40924177185, 45507434033, 48444826401,
  0, 0, 14584088994, 18630613554, 22675022610, 27186993714, 31229322002, 36311570994, 40924177170, 45507434034, 48444826386, 0,
  0, 0, 18630613539, 22672941587, 27186993699, 31229321747, 36311570979, 0, 0, 48409190931, 0, 0,
  0, 0, 23138572404, 26594678900, 32373880404, 36945606228, 0, 43506899060, 0, 0, 0, 0,
  0, 0, 26619774789, 32373871461, 36945749829, 41373886277, 43543791429, 48444842853, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 48444842550, 0, 0, 0, 0, 0,
  0, 0, 36945749319, 41373885767, 0, 48408799623, 0, 0, 0, 0, 0, 0,
  0, 0, 41376175224, 43506881656, 48408767128, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43543512969, 48408761001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48444826410, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2269471521, 0, 0,
  3025549857, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 3025549976
]⟩

private def group11_seed46 : TriangleEightLiftSeed :=
  {
    report := ⟨299522564837895, group11_pathWords46, 3, [0, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group11_pathWords46.checked 299522564837895 = true from checked_of_cells (cells := group11_pathCells46) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group11_pathCells47 : List (Option (WordWitness 11)) := [
  none, some w12203, none, some w20, none, some w2786, none, some w22458, none, some w2726, some w396, none,
  none, some w3482, some w19, some w41446, some w2785, none, some w22457, some w43514, some w2725, some w395, none, none,
  none, some w22037, none, some w41909, none, some w22456, none, some w10941, none, none, none, none,
  none, none, some w4499, some w3790, some w3792, some w3367, none, some w300, none, none, none, none,
  none, some w12238, none, some w3929, none, none, some w356, none, none, none, none, none,
  none, some w12247, none, some w43606, none, none, none, none, none, none, none, none,
  none, some w12261, none, none, none, none, none, none, none, none, none, none,
  none, some w12289, none, none, none, none, none, none, none, none, none, none,
  none, some w10936, some w22786, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5941, some w138, some w29, some w16144, some w20901, some w37382, some w754, some w16405, some w1497,
  none, none, none, some w35266, some w33, some w35938, some w20900, some w36977, some w759, some w4480, some w867, none,
  none, none, some w35267, some w35599, some w35946, some w36573, some w37380, some w9657, some w5431, none, none, none,
  none, none, none, some w36060, some w7575, some w6277, some w6691, some w10712, some w995, none, none, none,
  none, none, some w11942, some w13749, some w6671, some w21245, none, some w533, none, none, none, none,
  none, none, some w11966, some w37117, some w37879, none, some w521, none, none, none, none, none,
  none, none, some w11983, some w12013, none, none, none, none, none, none, none, none,
  none, none, some w12010, some w12026, some w21485, none, none, none, none, none, none, none,
  none, none, some w10709, some w21548, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w33062, none, none, none, some w15839, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w33372
]
private def group11_pathWords47 : PathTable 11 := ⟨#[
  0, 153168078257, 0, 298089816865, 0, 436870947617, 0, 591185556257, 0, 728121062177, 779126154017, 0,
  0, 251665996562, 298089816850, 371390561042, 436870947602, 0, 591185556242, 654820653842, 728121062162, 779126154002, 0, 0,
  0, 299196985635, 0, 444690968867, 0, 591185555747, 0, 728121061667, 0, 0, 0, 0,
  0, 0, 444690799444, 517983050580, 591147005524, 662265624148, 0, 761192281684, 0, 0, 0, 0,
  0, 444690801077, 0, 591147415397, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517983050582, 0, 654899821142, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591147414887, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662265615992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700645205897, 760807253897, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124785, 18630613553, 23211909921, 27304434225, 32374108961, 36949097265, 40926290721, 45507566385, 48695384625,
  0, 0, 0, 18699811602, 23211909906, 27793177362, 32374108946, 36345363218, 40926290706, 45507566354, 48695384626, 0,
  0, 0, 18699811603, 24319078691, 27793185555, 32374108451, 36949097235, 40926294307, 45507566355, 0, 0, 0,
  0, 0, 0, 27834595924, 32373939028, 36947326548, 41391191636, 43790333524, 48227710548, 0, 0, 0,
  0, 0, 27793174965, 32373940661, 36946687845, 41391601509, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373939030, 36424530518, 40931244630, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946687335, 41391600999, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 41391183480, 43790325368, 47550453368, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43783645065, 47574247305, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1164423954, 0, 0, 0, 2271585042, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2276538964
]⟩

private def group11_seed47 : TriangleEightLiftSeed :=
  {
    report := ⟨3009672698151431, group11_pathWords47, 3, [1, 3, 7]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group11_pathWords47.checked 3009672698151431 = true from checked_of_cells (cells := group11_pathCells47) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

def liftSeeds62 : Array TriangleEightLiftSeed := #[group11_seed0, group11_seed1, group11_seed2, group11_seed3, group11_seed4, group11_seed5, group11_seed6, group11_seed7, group11_seed8, group11_seed9, group11_seed10, group11_seed11, group11_seed12, group11_seed13, group11_seed14, group11_seed15, group11_seed16, group11_seed17, group11_seed18, group11_seed19, group11_seed20, group11_seed21, group11_seed22, group11_seed23, group11_seed24, group11_seed25, group11_seed26, group11_seed27, group11_seed28, group11_seed29, group11_seed30, group11_seed31, group11_seed32, group11_seed33, group11_seed34, group11_seed35, group11_seed36, group11_seed37, group11_seed38, group11_seed39, group11_seed40, group11_seed41, group11_seed42, group11_seed43, group11_seed44, group11_seed45, group11_seed46, group11_seed47]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group12_pathCells0 : List (Option (WordWitness 11)) := [
  none, none, none, some w20, none, some w22109, none, some w22425, none, some w44331, none, none,
  none, none, some w19, none, none, none, some w22423, none, some w22698, some w1941, none, none,
  none, some w3357, none, some w22108, none, some w22347, none, none, some w1965, none, none, none,
  none, none, some w543, none, some w22394, some w3367, some w22758, some w7749, none, none, none, none,
  none, none, none, some w3929, none, some w4511, some w356, none, none, none, none, none,
  none, none, some w22395, none, some w22759, some w5754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w22770, some w5202, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4959, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w35955, none, some w21016, none, some w39000, some w16629, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w21017, none, some w21436, some w7661, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w21448, some w6754, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6327, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w33231, none, some w7036, none, some w33908, some w16057, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9518, none, some w33909, some w16058, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5385, some w4877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11884
]
private def group12_pathWords0 : PathTable 11 := ⟨#[
  0, 0, 0, 298089816865, 0, 434390009777, 0, 591147657137, 0, 700707211697, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 591147005522, 0, 700542645842, 761192281682, 0, 0,
  0, 298089820451, 0, 434357373347, 0, 581517293987, 0, 0, 760836753827, 0, 0, 0,
  0, 0, 444690797140, 0, 582935056980, 662265624148, 728126009940, 788288180820, 0, 0, 0, 0,
  0, 0, 0, 591147415397, 0, 700645476197, 760807524197, 0, 0, 0, 0, 0,
  0, 0, 582935056982, 0, 728126009942, 788288180822, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728822339192, 797304837752, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 796840501562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 27793232468, 0, 36433441364, 0, 45507875412, 49268011604, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36433441366, 0, 45507875414, 49268011606, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45551343224, 49831630456, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49802531386, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1739666004, 0, 2309165652, 0, 2846962260, 3114472020, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165654, 0, 2846962262, 3114472022, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2735887992, 2972866168, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3076858170
]⟩

private def group12_seed0 : TriangleEightLiftSeed :=
  {
    report := ⟨11312084999488135, group12_pathWords0, 2, [3, 5, 7, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group12_pathWords0.checked 11312084999488135 = true from checked_of_cells (cells := group12_pathCells0) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group12_pathCells1 : List (Option (WordWitness 11)) := [
  none, some w304, some w346, some w1247, none, some w1838, none, some w7691, none, some w164, none, none,
  none, none, some w16716, none, some w1837, none, some w6342, none, some w163, some w14321, none, none,
  none, some w190, none, some w16746, none, none, none, some w6357, some w22868, none, none, none,
  none, some w334, some w16747, none, some w16808, some w2791, some w16903, some w1567, none, none, none, none,
  none, some w323, none, none, none, none, some w1864, none, none, none, none, none,
  none, some w327, none, none, some w16902, some w16961, none, none, none, none, none, none,
  none, some w332, none, none, some w16976, none, none, none, none, none, none, none,
  none, some w335, some w6022, none, none, none, none, none, none, none, none, none,
  none, some w341, some w1862, none, none, none, none, none, none, none, none, none,
  none, some w2199, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5939, some w16090, some w442, some w1885, some w6644, some w1888, none, some w171, some w651, none,
  none, none, some w5647, some w1835, none, some w3337, some w1887, some w16253, some w177, some w16381, some w21569, none,
  none, none, some w1884, some w217, none, some w16210, some w16252, some w2189, some w16380, some w13956, none, none,
  none, none, some w5943, some w393, some w16195, some w2931, some w3764, some w16382, none, none, none, none,
  none, none, some w6256, some w394, none, none, some w7610, some w1534, none, none, none, none,
  none, none, some w6262, some w412, none, some w16379, some w16484, none, none, none, none, none,
  none, none, some w6270, some w391, some w5973, some w21533, none, none, none, none, none, none,
  none, none, some w6279, some w361, some w1782, none, none, none, none, none, none, none,
  none, none, some w610, some w2478, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w15790, none, none, none, some w5923, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11807
]
private def group12_pathWords1 : PathTable 11 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 0, 581519485585, 0, 728121033505, 0, 0,
  0, 0, 288191112610, 0, 444690940690, 0, 581519481250, 0, 728121033490, 762767103026, 0, 0,
  0, 298089816595, 0, 444681332035, 0, 0, 0, 696213005635, 762767104547, 0, 0, 0,
  0, 371390554420, 444681366100, 0, 581526164020, 654820647220, 710406640180, 760923846228, 0, 0, 0, 0,
  0, 444690731845, 0, 0, 0, 0, 761059182437, 0, 0, 0, 0, 0,
  0, 517981942870, 0, 0, 709795879030, 761087563894, 0, 0, 0, 0, 0, 0,
  0, 591129691495, 0, 0, 762795214183, 0, 0, 0, 0, 0, 0, 0,
  0, 661982041720, 726154892920, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696108017545, 760800962441, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761087293594, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 13595211921, 18630613537, 23211909681, 27793183793, 32374080289, 0, 40926266145, 45507564593, 0,
  0, 0, 14049315090, 18630611250, 0, 27793183794, 32374080274, 36345385266, 40926266130, 44400415026, 47672944034, 0,
  0, 0, 18630611235, 23211909651, 0, 32364471619, 36345385251, 40926290451, 44400415011, 47672943939, 0, 0,
  0, 0, 23211872820, 27793170740, 31770350132, 36345356596, 40926290484, 44400415028, 0, 0, 0, 0,
  0, 0, 27792581445, 32373871429, 0, 0, 43538548581, 47557740389, 0, 0, 0, 0,
  0, 0, 32364442710, 36945605718, 0, 44362209398, 47674700886, 0, 0, 0, 0, 0,
  0, 0, 36794746215, 41373877607, 45384680807, 47567972743, 0, 0, 0, 0, 0, 0,
  0, 0, 38960125560, 43506751096, 47550060152, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43541424009, 47567955849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1164413202, 0, 0, 0, 2271560466, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2271584820
]⟩

private def group12_seed1 : TriangleEightLiftSeed :=
  {
    report := ⟨54048272171559, group12_pathWords1, 3, [1, 3, 7]⟩,
    ears := ⟨#[]⟩,
    edges := 22,
    validPaths := (show group12_pathWords1.checked 54048272171559 = true from checked_of_cells (cells := group12_pathCells1) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group12_pathCells2 : List (Option (WordWitness 11)) := [
  none, some w22010, some w22018, some w20, some w9813, some w6005, some w10894, some w538, some w22505, some w22732, some w22971, none,
  none, none, some w19, none, some w6004, none, some w537, none, some w22731, some w315, none, none,
  none, some w190, none, some w16744, none, some w2236, none, none, some w1248, none, none, none,
  none, some w22098, none, some w1566, none, some w16858, none, none, none, none, none, none,
  none, none, none, some w7690, none, some w8323, some w22975, none, none, none, none, none,
  none, some w22270, none, none, none, some w17023, none, none, none, none, none, none,
  none, some w22332, none, some w8322, some w17024, none, none, none, none, none, none, none,
  none, none, none, some w22974, none, none, none, none, none, none, none, none,
  none, some w22670, some w17022, none, none, none, none, none, none, none, none, none,
  none, some w22970, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w20605, some w3585, some w20740, some w3339, some w10647, some w21138, some w21406, some w21704,
  none, none, some w20537, some w71, some w3584, some w7080, some w3338, some w1096, some w21137, some w21407, some w21703, none,
  none, none, some w307, some w217, some w16147, some w2515, some w3218, none, none, some w8257, none, none,
  none, none, some w20661, some w20673, some w1914, some w1964, some w16329, some w16351, none, none, none, none,
  none, none, none, some w8844, some w7582, some w16324, some w8206, some w8941, none, none, none, none,
  none, none, some w20860, some w20954, none, none, some w16546, none, none, none, none, none,
  none, none, some w20955, some w21227, some w8205, some w10801, none, none, none, none, none, none,
  none, none, none, some w8884, some w21707, none, none, none, none, none, none, none,
  none, none, some w21307, some w8252, none, none, none, none, none, none, none, none,
  none, none, some w21705, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w33481, some w6610,
  some w5932, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w20156, some w11867, none, none, none, none, none, none, none,
  none, none, none, some w6614
]
private def group12_pathWords2 : PathTable 11 := ⟨#[
  0, 182877451825, 233947044385, 298089816865, 363335137825, 444617827105, 517884754465, 581519909665, 637139302945, 727015973665, 775649901089, 0,
  0, 0, 298089816850, 0, 444617827090, 0, 581519909650, 0, 727015973650, 774544857650, 0, 0,
  0, 298089816595, 0, 444617826835, 0, 581519909395, 0, 0, 774544857635, 0, 0, 0,
  0, 379940055700, 0, 517981943380, 0, 661982181460, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 581482752325, 0, 696110254405, 775680124805, 0, 0, 0, 0, 0,
  0, 516815462710, 0, 0, 0, 774580609334, 0, 0, 0, 0, 0, 0,
  0, 572466008935, 0, 696110107015, 774580609895, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 775679981144, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696110253385, 774578254505, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 775649898794, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19735656993, 22708445985, 27788614177, 32367797025, 36848417313, 39821206305, 45438498353, 48478118689,
  0, 0, 14621690274, 18630613554, 22708445970, 27788614194, 32367797010, 36344994354, 39821206290, 45438498354, 48478118674, 0,
  0, 0, 18630613539, 23211909651, 27788614179, 31764095507, 36344994339, 0, 0, 48411288083, 0, 0,
  0, 0, 23746259604, 26594678868, 32373880404, 36945606228, 41376184404, 43506890836, 0, 0, 0, 0,
  0, 0, 0, 31726938437, 36342769989, 41373886341, 43543660869, 48479998821, 0, 0, 0, 0,
  0, 0, 32300966454, 35779125558, 0, 0, 48411288118, 0, 0, 0, 0, 0,
  0, 0, 35779126119, 41373885831, 43543513479, 48479998823, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 43506881688, 48480007768, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43543659849, 48408761001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48478118698, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2488678945, 2839896865,
  3025549857, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2719180105, 3025547945, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3025547562
]⟩

private def group12_seed2 : TriangleEightLiftSeed :=
  {
    report := ⟨299516155679239, group12_pathWords2, 3, [0, 8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 38,
    validPaths := (show group12_pathWords2.checked 299516155679239 = true from checked_of_cells (cells := group12_pathCells2) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group12_pathCells3 : List (Option (WordWitness 11)) := [
  none, some w16713, some w16714, some w20, some w9813, some w9821, some w10894, some w14195, none, some w14260, some w14353, none,
  none, none, some w19, none, some w9820, none, some w14194, none, some w14259, some w315, none, none,
  none, some w190, none, some w14146, none, some w14198, none, none, some w1248, none, none, none,
  none, some w16724, none, some w1566, none, some w9016, none, none, none, none, none, none,
  none, some w16732, none, some w7690, none, some w8323, some w17032, none, none, none, none, none,
  none, none, none, none, none, some w17031, none, none, none, none, none, none,
  none, some w16818, none, some w8322, some w4737, none, none, none, none, none, none, none,
  none, some w16835, none, some w14354, none, none, none, none, none, none, none, none,
  none, none, some w12362, none, none, none, none, none, none, none, none, none,
  none, some w10996, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11915, some w3585, some w13709, some w3339, some w10647, some w10667, some w16386, some w10799,
  none, none, some w16094, some w71, some w3584, some w9598, some w3338, some w13782, some w10666, some w13878, some w10798, none,
  none, none, some w307, some w13684, some w13710, some w2515, some w13787, some w13811, none, some w5435, none, none,
  none, none, some w16114, some w16127, some w1914, some w9635, some w9659, some w10698, none, none, none, none,
  none, none, some w16128, some w8844, some w7582, some w16315, some w8206, some w8941, none, none, none, none,
  none, none, none, none, none, none, some w16553, none, none, none, none, none,
  none, none, some w16270, some w16301, some w8205, some w10801, none, none, none, none, none, none,
  none, none, some w16302, some w8884, some w14017, none, none, none, none, none, none, none,
  none, none, none, some w16532, none, none, none, none, none, none, none, none,
  none, none, some w10800, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w20053, none, none, some w6610,
  some w5932, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w20180, some w20370, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6614
]
private def group12_pathWords3 : PathTable 11 := ⟨#[
  0, 182411613745, 233347512865, 298089816865, 363335137825, 435025322785, 517884754465, 582660481825, 0, 719562564385, 775651998241, 0,
  0, 0, 298089816850, 0, 435025322770, 0, 582660481810, 0, 719562564370, 774544857650, 0, 0,
  0, 298089816595, 0, 435025322515, 0, 589574939155, 0, 0, 774544857635, 0, 0, 0,
  0, 370192054420, 0, 517981943380, 0, 654884025940, 0, 0, 0, 0, 0, 0,
  0, 425514731845, 0, 581482752325, 0, 696110254405, 775652254565, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 775652254006, 0, 0, 0, 0, 0, 0,
  0, 589574640295, 0, 696110107015, 774540274055, 0, 0, 0, 0, 0, 0, 0,
  0, 637101222520, 0, 775679981176, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 774540273545, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 775651995946, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19737754145, 22708445985, 27189082657, 32367797025, 36848417313, 39819125537, 44972660273, 48478249761,
  0, 0, 14584219554, 18630613554, 22708445970, 27189082674, 32367797010, 36416280114, 39819125522, 44972660274, 48478249746, 0,
  0, 0, 18630613539, 22708462099, 27189082659, 31764095507, 36848433699, 39819125267, 0, 48409059859, 0, 0,
  0, 0, 23138564244, 26594670740, 32373880404, 36408735316, 40930260564, 43506890900, 0, 0, 0, 0,
  0, 0, 26619644229, 31726938437, 36342769989, 40930251621, 43543660869, 48479998821, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 48478265910, 0, 0, 0, 0, 0,
  0, 0, 36848415399, 39818826407, 43543513479, 48479998823, 0, 0, 0, 0, 0, 0,
  0, 0, 39818832504, 43506881688, 48480007800, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 48408799113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48478249770, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985255969, 0, 0, 2839896865,
  3025549857, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2741324167, 3030000487, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 3025547562
]⟩

private def group12_seed3 : TriangleEightLiftSeed :=
  {
    report := ⟨303914168635911, group12_pathWords3, 3, [0, 6, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 28,
    validPaths := (show group12_pathWords3.checked 303914168635911 = true from checked_of_cells (cells := group12_pathCells3) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

def liftSeeds63 : Array TriangleEightLiftSeed := #[group12_seed0, group12_seed1, group12_seed2, group12_seed3]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def liftSeeds (index : Nat) : Option TriangleEightLiftSeed :=
  let batches : Array (Array TriangleEightLiftSeed) :=
    #[liftSeeds0, liftSeeds1, liftSeeds2, liftSeeds3, liftSeeds4, liftSeeds5, liftSeeds6, liftSeeds7, liftSeeds8, liftSeeds9, liftSeeds10, liftSeeds11, liftSeeds12, liftSeeds13, liftSeeds14, liftSeeds15, liftSeeds16, liftSeeds17, liftSeeds18, liftSeeds19, liftSeeds20, liftSeeds21, liftSeeds22, liftSeeds23, liftSeeds24, liftSeeds25, liftSeeds26, liftSeeds27, liftSeeds28, liftSeeds29, liftSeeds30, liftSeeds31, liftSeeds32, liftSeeds33, liftSeeds34, liftSeeds35, liftSeeds36, liftSeeds37, liftSeeds38, liftSeeds39, liftSeeds40, liftSeeds41, liftSeeds42, liftSeeds43, liftSeeds44, liftSeeds45, liftSeeds46, liftSeeds47, liftSeeds48, liftSeeds49, liftSeeds50, liftSeeds51, liftSeeds52, liftSeeds53, liftSeeds54, liftSeeds55, liftSeeds56, liftSeeds57, liftSeeds58, liftSeeds59, liftSeeds60, liftSeeds61, liftSeeds62, liftSeeds63]
  (batches[index / 48]?).bind (·[index % 48]?)

structure LiftReceipt where
  record : TriangleEightLift
  checked : record.checked liftSeeds = true
  paired : record.mode = 4 → ∃ atlas : TrianglePairAtlas, atlas.checked record = true

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group14_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_pathCells1 : List (Option (WordWitness 12)) := [
  none, some w8375, some w6821, some w5761, some w9945, some w23245, some w17162, none, some w23260, some w23270, some w23288, some w23306,
  none, none, none, some w5760, none, some w23244, some w17160, none, none, some w23269, some w23287, some w17192,
  none, none, none, some w17155, none, some w17159, none, none, none, some w6828, some w17181, none,
  none, none, none, none, some w6822, some w23246, some w23250, none, some w17169, some w23271, some w23289, some w17187,
  none, none, none, none, none, some w6823, none, none, some w17173, some w17177, some w17183, some w17191,
  none, none, none, none, none, none, some w6824, none, some w17171, some w23279, some w17184, some w17188,
  none, none, none, none, none, none, none, some w6825, some w23264, some w23278, some w23286, some w17189,
  none, none, none, none, none, none, none, none, some w6826, none, none, some w6830,
  none, none, none, none, none, none, none, none, none, some w6827, some w6829, some w9953,
  none, none, none, none, none, none, none, none, none, none, some w17182, some w17186,
  none, none, none, none, none, none, none, none, none, none, none, some w23305,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23226, none, some w23229, some w23236,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14425, some w12432,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w46312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23208, none, some w23213, some w23223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14423, some w23224,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17148
]
private def group14_pathWords1 : PathTable 12 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390561057, 436954833697, 517983654945, 0, 654820256561, 728121062177, 779126154017, 861581038625,
  0, 0, 0, 298089816850, 0, 436954833682, 508346014258, 0, 0, 728121062162, 779126154002, 873329105458,
  0, 0, 0, 298090017299, 0, 444742320659, 0, 0, 0, 728121033235, 809725411859, 0,
  0, 0, 0, 0, 371390558500, 436954833700, 517982989140, 0, 654820716836, 728121062180, 779126154020, 860979147044,
  0, 0, 0, 0, 0, 444690797125, 0, 0, 662276179813, 728210018885, 809763017285, 872476673893,
  0, 0, 0, 0, 0, 0, 517982987350, 0, 656244024406, 728210023510, 809763021910, 861580371030,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 656244098407, 728209966439, 778497665415, 861580445031,
  0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 872702826104,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 769105684361, 872721770377,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 809725411898, 860978684218,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 860978684219,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 41390589287, 0, 48656263559, 54543926631,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48088049545, 54530500489,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53811167803,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985831, 0, 3004319079, 3409069415,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2990892937, 3411289001,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3365548331
]⟩

private def group14_pathCells2 : List (Option (WordWitness 12)) := [
  none, some w8375, some w6821, some w5761, some w9945, some w12436, none, some w23254, some w9948, some w46356, none, none,
  none, none, none, some w5760, none, some w12437, none, some w12438, none, some w23267, some w9950, none,
  none, none, none, some w17154, none, some w11032, none, some w14427, none, some w6828, some w12439, none,
  none, none, none, none, some w6822, none, some w14426, some w9085, some w9947, some w17176, some w23283, some w9954,
  none, none, none, none, none, some w6823, none, some w14430, some w17170, some w9949, some w9951, some w17193,
  none, none, none, none, none, none, some w6824, some w17165, some w9946, some w11033, some w9952, some w46401,
  none, none, none, none, none, none, none, some w6825, none, some w14432, none, none,
  none, none, none, none, none, none, none, none, some w6826, none, some w14435, some w6830,
  none, none, none, none, none, none, none, none, none, some w6827, some w6829, some w14437,
  none, none, none, none, none, none, none, none, none, none, some w17179, some w12440,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w46280, none, none, some w17150, some w23228, none, some w46302,
  none, none, none, none, none, none, none, none, some w17151, some w14424, none, some w23232,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12431, none, some w46301,
  none, none, none, none, none, none, none, none, none, none, none, some w23238,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14421, none, none, some w23207, some w23211, none, some w46267,
  none, none, none, none, none, none, none, none, some w14422, some w12429, none, some w12430,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23209, none, some w46268,
  none, none, none, none, none, none, none, none, none, none, none, some w46266
]
private def group14_pathWords2 : PathTable 12 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390561057, 444690803649, 0, 581519424449, 662422574113, 728121033265, 0, 0,
  0, 0, 0, 298089816850, 0, 444690840594, 0, 591157224770, 0, 700561450306, 771643368770, 0,
  0, 0, 0, 283949631907, 0, 434911021475, 0, 581519457299, 0, 728121033235, 765668592035, 0,
  0, 0, 0, 0, 371390558500, 0, 517983682852, 591148054100, 662249895508, 728126722852, 765487248980, 873901732132,
  0, 0, 0, 0, 0, 444690797125, 0, 591157531205, 654911287877, 728126132805, 788288180805, 873901732421,
  0, 0, 0, 0, 0, 0, 517982987350, 582975956054, 654901847126, 728126137430, 788288185430, 872435849334,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 703234983271, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 807775000184, 872702826104,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 769105684361, 829772097417,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 769408792730, 873863586106,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 27846062661, 0, 0, 40931365445, 45507883589, 0, 51869484901,
  0, 0, 0, 0, 0, 0, 0, 0, 40931370070, 43952186454, 0, 51845437558,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43793082249, 0, 51846145929,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54616474170,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1739788869, 0, 0, 2558210629, 2747011653, 0, 3241326437,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911830, 2736900982, 0, 3408995414,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2735912841, 0, 3241326473,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3240851610
]⟩

private def group14_pathCells3 : List (Option (WordWitness 12)) := [
  none, some w8375, some w6821, some w5761, some w9945, none, none, none, some w9948, some w23268, none, none,
  none, none, none, some w5760, none, none, none, some w12438, some w17174, none, some w9950, none,
  none, none, none, none, some w17156, some w11032, none, none, none, some w6828, some w12439, none,
  none, none, none, none, some w6822, none, none, some w9085, some w9947, some w14433, some w14436, some w9954,
  none, none, none, none, none, some w6823, none, some w14429, some w14431, some w9949, some w9951, some w14438,
  none, none, none, none, none, none, some w6824, some w14428, some w9946, some w11033, some w9952, some w14439,
  none, none, none, none, none, none, none, some w6825, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6826, none, some w23290, some w6830,
  none, none, none, none, none, none, none, none, none, some w6827, some w6829, some w9953,
  none, none, none, none, none, none, none, none, none, none, some w17180, some w12440,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17149, none, some w46281, some w17150, none, none, none,
  none, none, none, none, none, none, none, some w46283, some w17151, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w46287, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14421, none, some w46250, some w23207, none, none, none,
  none, none, none, none, none, none, none, some w46251, some w14422, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w46254
]
private def group14_pathWords3 : PathTable 12 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390561057, 0, 0, 0, 662422574113, 703241540641, 0, 0,
  0, 0, 0, 298089816850, 0, 0, 0, 591157224770, 662427886914, 0, 771643368770, 0,
  0, 0, 0, 0, 361511750051, 434911021475, 0, 0, 0, 728121033235, 765668592035, 0,
  0, 0, 0, 0, 371390558500, 0, 0, 591148054100, 662249895508, 728127713572, 809477222692, 873901732132,
  0, 0, 0, 0, 0, 444690797125, 0, 591146432357, 654927139397, 728126132805, 788288180805, 857007657541,
  0, 0, 0, 0, 0, 0, 517982987350, 583229580374, 654901847126, 728126137430, 788288185430, 857007662166,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 787677854360, 872702826104,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 769105684361, 872721770377,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 809439076666, 873863586106,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 27861914181, 0, 36451848773, 40931365445, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 36946650198, 40931370070, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 41391773304, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1739788869, 0, 2309165637, 2558210629, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2309170262, 2586911830, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586913656
]⟩

private def group14_pathCells4 : List (Option (WordWitness 12)) := [
  none, some w8375, some w6821, some w5761, some w9945, some w12436, none, some w23254, some w9948, some w23268, none, none,
  none, none, none, some w5760, none, some w12437, none, some w12438, some w46350, some w23267, some w9950, none,
  none, none, none, some w17154, some w46317, some w11032, none, some w14427, none, some w6828, some w12439, none,
  none, none, none, none, some w6822, none, some w14426, some w46339, some w9947, some w14433, some w14436, some w9954,
  none, none, none, none, none, some w6823, none, some w14430, some w14431, some w9949, some w9951, some w14438,
  none, none, none, none, none, none, some w6824, some w14428, some w9946, some w46361, some w9952, some w14439,
  none, none, none, none, none, none, none, some w6825, none, some w14432, none, none,
  none, none, none, none, none, none, none, none, some w6826, none, some w14435, some w6830,
  none, none, none, none, none, none, none, none, none, some w6827, some w6829, some w14437,
  none, none, none, none, none, none, none, none, none, none, some w17180, some w12440,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17149, none, none, some w17150, some w46291, none, none,
  none, none, none, none, none, none, none, none, some w46285, some w14424, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12431, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14421, none, none, some w46252, some w23211, none, none,
  none, none, none, none, none, none, none, none, some w14422, some w12429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23209
]
private def group14_pathWords4 : PathTable 12 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390561057, 444690803649, 0, 581519424449, 662422574113, 703241540641, 0, 0,
  0, 0, 0, 298089816850, 0, 444690840594, 0, 591157224770, 662260114754, 700561450306, 771643368770, 0,
  0, 0, 0, 283949631907, 361343977891, 434911021475, 0, 581519457299, 0, 728121033235, 765668592035, 0,
  0, 0, 0, 0, 371390558500, 0, 517983682852, 591157248292, 662249895508, 728127713572, 809477222692, 873901732132,
  0, 0, 0, 0, 0, 444690797125, 0, 591157531205, 654927139397, 728126132805, 788288180805, 857007657541,
  0, 0, 0, 0, 0, 0, 517982987350, 583229580374, 654901847126, 728127054934, 788288185430, 857007662166,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 703234983271, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 807775000184, 872702826104,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 769105684361, 829772097417,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 809439076666, 873863586106,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 27861914181, 0, 0, 40931365445, 45507940933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40932287574, 43952186454, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43793082249, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1739788869, 0, 0, 2558267973, 2747011653, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911830, 2736900982, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2735912841
]⟩

private def group14_pathCells5 : List (Option (WordWitness 12)) := [
  none, some w8375, some w6821, some w5761, some w9945, none, some w23252, some w23257, some w23266, some w23274, some w23298, some w23311,
  none, none, none, some w5760, none, none, none, some w23256, none, some w23273, some w23297, none,
  none, none, none, some w23240, none, none, some w23253, some w23259, none, some w6828, some w23294, some w23312,
  none, none, none, none, some w6822, none, some w23248, some w23258, some w23261, some w23275, some w23299, some w23302,
  none, none, none, none, none, some w6823, some w23249, some w23255, some w23262, some w23272, some w23282, some w23303,
  none, none, none, none, none, none, some w6824, none, none, none, none, some w23313,
  none, none, none, none, none, none, none, some w6825, none, some w23280, some w23295, some w23314,
  none, none, none, none, none, none, none, none, some w6826, some w23281, some w23296, some w6830,
  none, none, none, none, none, none, none, none, none, some w6827, some w6829, some w9953,
  none, none, none, none, none, none, none, none, none, none, some w46368, some w23304,
  none, none, none, none, none, none, none, none, none, none, none, some w17185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12431, some w14425, some w12432,
  none, none, none, none, none, none, none, none, none, none, some w23231, some w46304,
  none, none, none, none, none, none, none, none, none, none, none, some w17152,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23212, some w14423, some w23220,
  none, none, none, none, none, none, none, none, none, none, some w23216, some w23218,
  none, none, none, none, none, none, none, none, none, none, none, some w23219
]
private def group14_pathWords5 : PathTable 12 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390561057, 0, 518009541665, 581644690209, 662427816993, 728121520929, 809190925089, 874436252705,
  0, 0, 0, 298089816850, 0, 0, 0, 581644690194, 0, 728121520914, 809190925074, 0,
  0, 0, 0, 298089820691, 0, 0, 518009541667, 591571272211, 0, 728121033235, 796840509971, 874436252707,
  0, 0, 0, 0, 371390558500, 0, 510222020900, 581644690212, 654828056868, 728121520932, 809190925092, 852426895652,
  0, 0, 0, 0, 0, 444690797125, 510222021189, 581644259909, 654828057157, 728121520709, 764834056037, 852426895941,
  0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0, 0, 874465272918,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 728853792103, 797304833383, 874465346919,
  0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 728854976120, 797306017400, 872702826104,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 769105684361, 872721770377,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 796840510010, 852426957114,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 852426895659,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 43793082249, 48088049545, 54530500489,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50572042554, 53276684858,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53276681003,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2747033481, 2990892937, 3327402921,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3160752698, 3327402298,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3327402299
]⟩

private def row0Data : TriangleEightLift :=
  ⟨17901558972951, group14_pathWords0,
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 4, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954383207984766906403979264, 5368834951726220693720429308564996096, 5368835030954383226431510980113530881,
  5369179118864182658002935663753756672, 5368835030954463598895440132629921792, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308564996096, 5368835030954465775611240830357012480, 5369190686175992584923878635195662336, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369196549059935796157206243422896128, 5368835030954467915433553380664999936, 5369201223521609435497740951116447744, 5368835030954383226431510980113530881,
  5369203204225672753274782739828113408, 5368835030954463598895440132629926442, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308564996096, 5368835030954470534871211847421329408, 5369341853510074745007420022281535488, 5368835030954383226431510980113530881,
  5369214454624752398248380099710746624, 5368835030954463598895440132629926584, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369215722275352921625686844532654080, 5368835030954465775611240830357017288, 5369190686175992584923878635195667145, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530880, 5368835030954383226431532025453281280, 5368835030954383226431510980113530881,
  5368835030954383226431532145712365568, 5368835030954383226431510980113535810, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431532274561384448, 5368835030954383226431510980113535840, 5368835030954383226431530260221727585, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431532343280861184, 5368835030954383226431510980113535856, 5368835030954383226431530831452377969, 5368835030954383226431510980113530881,
  5368835030954383226431530938826560370, 5368835030954383226431510980113535530, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩

private def row0Atlas : TrianglePairAtlas :=
  ⟨17901558972951, 0, [
      ⟨22, 1, .cycle [0, 1, 2, 9, 8, 7, 6, 5, 4, 10, 11]⟩,
      ⟨22, 2, .cycle [0, 1, 11, 10, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨22, 4, .cycle [1, 3, 4, 5, 6, 7, 8, 9, 2, 11, 10]⟩,
      ⟨22, 6, .clique 3078⟩,
      ⟨22, 8, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨22, 12, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨22, 16, .cycle [0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨22, 17, .cycle [0, 1, 2, 9, 8, 7, 6, 5, 4, 10, 11]⟩,
      ⟨22, 18, .cycle [0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨22, 20, .cycle [0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨22, 22, .clique 3078⟩,
      ⟨22, 32, .cycle [1, 2, 9, 8, 7, 6, 5, 11, 10, 4, 3]⟩,
      ⟨22, 34, .cycle [0, 1, 11, 10, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨22, 36, .cycle [1, 2, 9, 8, 7, 6, 5, 11, 10, 4, 3]⟩,
      ⟨22, 40, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨22, 64, .cycle [0, 1, 3, 4, 10, 11, 6, 7, 8, 9, 2]⟩,
      ⟨22, 65, .cycle [0, 1, 2, 9, 8, 7, 6, 5, 4, 10, 11]⟩,
      ⟨22, 66, .cycle [0, 1, 3, 4, 10, 11, 6, 7, 8, 9, 2]⟩,
      ⟨22, 68, .cycle [0, 1, 3, 4, 10, 11, 6, 7, 8, 9, 2]⟩,
      ⟨22, 70, .clique 3078⟩,
      ⟨22, 72, .cycle [0, 1, 3, 4, 10, 11, 6, 7, 8, 9, 2]⟩,
      ⟨22, 80, .cycle [0, 1, 3, 4, 10, 11, 6, 7, 8, 9, 2]⟩,
      ⟨22, 128, .budget {
    report := ⟨41505966123591418391, group14_pathWords1, 2, [6, 8, 10, 11]⟩,
    ears := ⟨#[]⟩,
    edges := 16,
    validPaths := (show group14_pathWords1.checked 41505966123591418391 = true from checked_of_cells (cells := group14_pathCells1) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }⟩,
      ⟨22, 130, .cycle [0, 1, 11, 10, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨22, 132, .cycle [1, 3, 4, 5, 6, 7, 8, 9, 2, 11, 10]⟩,
      ⟨22, 136, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨22, 144, .cycle [0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨22, 160, .cycle [1, 2, 9, 8, 7, 6, 5, 11, 10, 4, 3]⟩,
      ⟨22, 256, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨22, 257, .cycle [0, 1, 2, 9, 8, 7, 6, 5, 4, 10, 11]⟩,
      ⟨22, 258, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨22, 260, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨22, 262, .clique 3078⟩,
      ⟨22, 264, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨22, 272, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨22, 288, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨22, 320, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨22, 512, .cycle [1, 2, 10, 11, 9, 8, 7, 6, 5, 4, 3]⟩,
      ⟨22, 514, .cycle [0, 1, 11, 9, 8, 7, 6, 5, 4, 10, 2]⟩,
      ⟨22, 520, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨22, 528, .cycle [0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨22, 544, .cycle [1, 2, 9, 8, 7, 6, 5, 11, 10, 4, 3]⟩,
      ⟨22, 576, .cycle [0, 1, 3, 4, 10, 11, 6, 7, 8, 9, 2]⟩,
      ⟨22, 640, .cycle [1, 2, 10, 11, 9, 8, 7, 6, 5, 4, 3]⟩,
      ⟨70, 1, .budget {
    report := ⟨36931997752043258391, group14_pathWords2, 2, [4, 5, 8, 9, 11]⟩,
    ears := ⟨#[]⟩,
    edges := 16,
    validPaths := (show group14_pathWords2.checked 36931997752043258391 = true from checked_of_cells (cells := group14_pathCells2) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }⟩,
      ⟨70, 2, .cycle [1, 3, 4, 5, 6, 7, 8, 9, 2, 10, 11]⟩,
      ⟨70, 4, .cycle [1, 3, 4, 5, 6, 7, 8, 9, 2, 11, 10]⟩,
      ⟨70, 6, .clique 3078⟩,
      ⟨70, 8, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨70, 12, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨70, 16, .cycle [0, 1, 3, 4, 11, 10, 6, 7, 8, 9, 2]⟩,
      ⟨70, 17, .cycle [0, 1, 3, 4, 11, 10, 6, 7, 8, 9, 2]⟩,
      ⟨70, 18, .cycle [0, 1, 3, 4, 11, 10, 6, 7, 8, 9, 2]⟩,
      ⟨70, 20, .cycle [0, 1, 3, 4, 11, 10, 6, 7, 8, 9, 2]⟩,
      ⟨70, 22, .clique 3078⟩,
      ⟨70, 32, .cycle [1, 2, 9, 8, 7, 6, 10, 11, 5, 4, 3]⟩,
      ⟨70, 34, .cycle [1, 2, 9, 8, 7, 6, 10, 11, 5, 4, 3]⟩,
      ⟨70, 36, .cycle [1, 2, 9, 8, 7, 6, 10, 11, 5, 4, 3]⟩,
      ⟨70, 40, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨70, 64, .budget {
    report := ⟨39201811964237988375, group14_pathWords3, 2, [4, 5, 7, 8]⟩,
    ears := ⟨#[]⟩,
    edges := 16,
    validPaths := (show group14_pathWords3.checked 39201811964237988375 = true from checked_of_cells (cells := group14_pathCells3) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }⟩,
      ⟨70, 65, .budget {
    report := ⟨39237840761256952343, group14_pathWords4, 2, [4, 5, 8, 9]⟩,
    ears := ⟨#[]⟩,
    edges := 17,
    validPaths := (show group14_pathWords4.checked 39237840761256952343 = true from checked_of_cells (cells := group14_pathCells4) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }⟩,
      ⟨70, 66, .cycle [1, 3, 4, 5, 6, 7, 8, 9, 2, 10, 11]⟩,
      ⟨70, 68, .cycle [1, 3, 4, 5, 6, 7, 8, 9, 2, 11, 10]⟩,
      ⟨70, 70, .clique 3078⟩,
      ⟨70, 72, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨70, 80, .cycle [0, 1, 3, 4, 11, 10, 6, 7, 8, 9, 2]⟩,
      ⟨70, 128, .cycle [1, 2, 9, 8, 7, 11, 10, 6, 5, 4, 3]⟩,
      ⟨70, 130, .cycle [1, 2, 9, 8, 7, 11, 10, 6, 5, 4, 3]⟩,
      ⟨70, 132, .cycle [1, 2, 9, 8, 7, 11, 10, 6, 5, 4, 3]⟩,
      ⟨70, 136, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨70, 144, .cycle [0, 1, 3, 4, 11, 10, 6, 7, 8, 9, 2]⟩,
      ⟨70, 160, .cycle [1, 2, 9, 8, 7, 6, 10, 11, 5, 4, 3]⟩,
      ⟨70, 256, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨70, 257, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨70, 258, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨70, 260, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨70, 262, .clique 3078⟩,
      ⟨70, 264, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨70, 272, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨70, 288, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨70, 320, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨70, 512, .cycle [1, 2, 10, 11, 9, 8, 7, 6, 5, 4, 3]⟩,
      ⟨70, 514, .cycle [1, 2, 10, 11, 9, 8, 7, 6, 5, 4, 3]⟩,
      ⟨70, 520, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨70, 528, .cycle [0, 1, 3, 4, 11, 9, 8, 7, 6, 10, 2]⟩,
      ⟨70, 544, .cycle [1, 2, 9, 8, 7, 6, 10, 11, 5, 4, 3]⟩,
      ⟨70, 576, .cycle [1, 2, 10, 11, 9, 8, 7, 6, 5, 4, 3]⟩,
      ⟨70, 640, .cycle [1, 2, 9, 8, 7, 11, 10, 6, 5, 4, 3]⟩,
      ⟨262, 1, .cycle [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨262, 2, .cycle [1, 3, 4, 5, 6, 7, 8, 9, 2, 10, 11]⟩,
      ⟨262, 4, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 2]⟩,
      ⟨262, 6, .clique 3078⟩,
      ⟨262, 8, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨262, 12, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 2]⟩,
      ⟨262, 16, .cycle [0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨262, 17, .cycle [0, 1, 10, 2, 9, 8, 7, 6, 5, 4, 11]⟩,
      ⟨262, 18, .cycle [0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨262, 20, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 2]⟩,
      ⟨262, 22, .clique 3078⟩,
      ⟨262, 32, .budget {
    report := ⟨38055645859072197143, group14_pathWords5, 2, [8, 9, 10, 11]⟩,
    ears := ⟨#[]⟩,
    edges := 16,
    validPaths := (show group14_pathWords5.checked 38055645859072197143 = true from checked_of_cells (cells := group14_pathCells5) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }⟩,
      ⟨262, 34, .cycle [1, 3, 4, 5, 6, 7, 8, 9, 2, 10, 11]⟩,
      ⟨262, 36, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 2]⟩,
      ⟨262, 40, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨262, 64, .cycle [0, 1, 3, 4, 5, 6, 11, 10, 8, 9, 2]⟩,
      ⟨262, 65, .cycle [0, 1, 3, 4, 5, 6, 11, 10, 8, 9, 2]⟩,
      ⟨262, 66, .cycle [0, 1, 3, 4, 5, 6, 11, 10, 8, 9, 2]⟩,
      ⟨262, 68, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 2]⟩,
      ⟨262, 70, .clique 3078⟩,
      ⟨262, 72, .cycle [0, 1, 3, 4, 5, 6, 11, 10, 8, 9, 2]⟩,
      ⟨262, 80, .cycle [0, 1, 3, 4, 5, 6, 11, 10, 8, 9, 2]⟩,
      ⟨262, 128, .cycle [1, 2, 9, 8, 10, 11, 7, 6, 5, 4, 3]⟩,
      ⟨262, 130, .cycle [1, 2, 9, 8, 10, 11, 7, 6, 5, 4, 3]⟩,
      ⟨262, 132, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 2]⟩,
      ⟨262, 136, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨262, 144, .cycle [0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 2]⟩,
      ⟨262, 160, .cycle [1, 2, 9, 8, 10, 11, 7, 6, 5, 4, 3]⟩,
      ⟨262, 256, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨262, 257, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨262, 258, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨262, 260, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 2]⟩,
      ⟨262, 262, .clique 3078⟩,
      ⟨262, 264, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨262, 272, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨262, 288, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨262, 320, .cycle [0, 1, 3, 4, 5, 6, 7, 8, 11, 10, 2]⟩,
      ⟨262, 512, .cycle [1, 2, 9, 11, 10, 8, 7, 6, 5, 4, 3]⟩,
      ⟨262, 514, .cycle [1, 2, 9, 11, 10, 8, 7, 6, 5, 4, 3]⟩,
      ⟨262, 520, .cycle [1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 10]⟩,
      ⟨262, 528, .cycle [0, 1, 10, 8, 7, 6, 5, 4, 11, 9, 2]⟩,
      ⟨262, 544, .cycle [1, 2, 9, 11, 10, 8, 7, 6, 5, 4, 3]⟩,
      ⟨262, 576, .cycle [0, 1, 3, 4, 5, 6, 11, 9, 8, 10, 2]⟩,
      ⟨262, 640, .cycle [1, 2, 9, 8, 10, 11, 7, 6, 5, 4, 3]⟩]⟩

private def group14_row0 : LiftReceipt where
  record := row0Data
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords0.checked 17901558972951 = true from checked_of_cells (cells := group14_pathCells0) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := fun _ => ⟨row0Atlas, (show row0Atlas.checked row0Data = true from by decide +kernel)⟩

private def group14_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 663696523825, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row1 : LiftReceipt where
  record := ⟨26697651995159, group14_pathWords6,
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 3, 1, [], #[
  5368834951726220693720429308564996096, 5368835030954460813437085002487627776, 5369172939067585239194821812282195968, 5368835030954383226431510980113530881,
  5369177296616524944132701691379253248, 5368835030954460813437085002487632133, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369187279365003659900622633357737984, 5368835030954460813437085002487632251, 5369172939067585239194841088095424904, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369196469831857454386076986562969600, 5368835030954460813437085002487632367, 5369172939067585239194841663611736590, 5368835030954383226431510980113530881,
  5369177296616524944132701691379253248, 5368835030954463322194279026986651909, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531162164854784, 5368835030954383226431510980113535613, 5368835030954383226431531162164859540, 5368835030954383226431510980113530881,
  5368835030954383226431529534372254389, 5368835030954383226431510980113535237, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531793525047296, 5368835030954383226431510980113535754, 5368835030954383226431531793525052196, 5368835030954383226431510980113530881,
  5368835030954383226431529534372254528, 5368835030954383226431510980113535237, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531793525052254, 5368835030954383226431510980113535355, 5368835030954383226431530260221727112, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531793525047296, 5368835030954383226431510980113535471, 5368835030954383226431530827157410318, 5368835030954383226431510980113530881,
  5368835030954383226431529534372254528, 5368835030954383226431510980113535471, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords6.checked 26697651995159 = true from checked_of_cells (cells := group14_pathCells6) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 3 ≠ 4) eq)

private def group14_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591218950705, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row2 : LiftReceipt where
  record := ⟨22299605484055, group14_pathWords7,
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 3, 1, [], #[
  5368834951726220693720429308564996096, 5368835030954460794990340928778076160, 5369171829873310021047369691158216704, 5368835030954383226431510980113530881,
  5369177217388362411421620019830784000, 5368835030954460794990340928778080516, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369187200136841127189521917924212736, 5368835030954460794990340928778080634, 5369171829873310021047369691158221191, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530466380152832, 5368835030954383226431510980113535470, 5368835030954383226431529238019510797, 5368835030954383226431510980113530881,
  5368835030954383226431529530077286951, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369207244861962050667156504805310464, 5368835030954460794990340928778080892, 5369171829873310021047369691158221459, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369187200136841127189542099975536640, 5368835030954465222208918619070468474, 5369171829873310021047369691158221191, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531789230080000, 5368835030954383226431510980113535753, 5368835030954383226431529238019511075, 5368835030954383226431510980113530881,
  5368835030954383226431529530077287231, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531789230084957, 5368835030954383226431510980113535354, 5368835030954383226431529238019510663, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530466380152832, 5368835030954383226431510980113535470, 5368835030954383226431529238019510797, 5368835030954383226431510980113530881,
  5368835030954383226431529530077286951, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords7.checked 22299605484055 = true from checked_of_cells (cells := group14_pathCells7) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 3 ≠ 4) eq)

private def group14_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591218950705, 663696523825, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row3 : LiftReceipt where
  record := ⟨31095698506263, group14_pathWords8,
    [0, 3, 4, 6, 8], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954460794990340928778076160, 5369171829873310021047369691158216704, 5368835030954383226431510980113530881,
  5368834951726220693720429308833497088, 5368835030954463322194279026986651908, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369187200136841127189548181649227776, 5368835030954465222208918619070468474, 5369171829873310021047369691158221191, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535470, 5368835030954383226431529238019510797, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531157869887488, 5368835030954383226431510980113535612, 5368835030954383226431529238019510931, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535754, 5368835030954383226431529238019511075, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531789230086601, 5368835030954383226431510980113535354, 5368835030954383226431529238019510663, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535470, 5368835030954383226431529238019510797, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  8988003008165781342108818882496235203, 8988003008165781342108818882496235203, 8988003008165781342108818882496235203, 8988003008165781342108818882496235203,
  8988003008165781342108818882496235203, 8988003008165781342108818882496235203, 8988003008165781342108818882496235203, 8988003008165781342108818882496235203,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords8.checked 31095698506263 = true from checked_of_cells (cells := group14_pathCells8) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group14_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row4 : LiftReceipt where
  record := ⟨20100582228503, group14_pathWords9,
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 3, 1, [], #[
  5368834951726220693720429308564996096, 5368835030954383207984766906403979264, 5369172780611260173772676735681036288, 5368835030954383226431510980113530881,
  5369307785400105823287206129092853760, 5368835030954463598895440132629921792, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530019703554048, 5368835030954383226431510980113535353, 5368835030954383226431530019703558534, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369194409899632065066574966977331200, 5368835030954467362031231169378456045, 5369194409899626567936841001530954252, 5368835030954383226431510980113530881,
  5369194409899632065066574966977270310, 5368835030954467362031231169378456045, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369207165633799517956074833256775680, 5368835030954470018362377783553888891, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369207165633799517956074833218441908, 5368835030954470018362377783553888891, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530019703558852, 5368835030954383226431510980113535353, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535752, 5368835030954383226431532012568384290, 5368835030954383226431510980113530881,
  5368835030954383226431532145712365568, 5368835030954383226431510980113535752, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530019703554048, 5368835030954383226431510980113535353, 5368835030954383226431530019703558534, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530462085190510, 5368835030954383226431510980113535469, 5368835030954383226431530462085190156, 5368835030954383226431510980113530881,
  5368835030954383226431530462085190182, 5368835030954383226431510980113535469, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords9.checked 20100582228503 = true from checked_of_cells (cells := group14_pathCells9) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 3 ≠ 4) eq)

private def group14_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 663696523825, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row5 : LiftReceipt where
  record := ⟨28896675250711, group14_pathWords10,
    [0], 1, 0, [], #[
  5368834951726220693720429308836773888, 5368834951726220693720429308565061632, 5368834951726220693720429308836773888, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833562624, 5368834951726220693720429308565061632, 5368834951726220693720429308833562624, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords10.checked 28896675250711 = true from checked_of_cells (cells := group14_pathCells10) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 591218950705, 654888485425, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row6 : LiftReceipt where
  record := ⟨24498628739607, group14_pathWords11,
    [0], 1, 0, [], #[
  5368834951726220693720429308836642816, 5368834951726220693720429308565061632, 5368834951726220693720429308836642816, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords11.checked 24498628739607 = true from checked_of_cells (cells := group14_pathCells11) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 591218950705, 663696523825, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row7 : LiftReceipt where
  record := ⟨33294721761815, group14_pathWords12,
    [0], 1, 0, [], #[
  5368834951726220693720429308836642816, 5368834951726220693720429308565061632, 5368834951726220693720429308836642816, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8987865864216437219226445432095965184, 8987865864216437219226445432095965184, 8987865864216437219226445432095965184, 8987865864216437219226445432095965184,
  8987865864216437219226445432095965184, 8987865864216437219226445432095965184, 8987865864216437219226445432095965184, 8987865864216437219226445432095965184,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords12.checked 33294721761815 = true from checked_of_cells (cells := group14_pathCells12) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row8 : LiftReceipt where
  record := ⟨19001070600727, group14_pathWords13,
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 3, 1, [], #[
  5368834951726220693720429308564996096, 5368835030954383207984766906403979264, 5369298753389579197152701914850263040, 5368835030954383226431510980113530881,
  5368835030954383226431529521487347712, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369186170170728423306408167733264384, 5368835030954465203762174545360916856, 5369186170170728423306408167733264384, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369194330671469532355493295428861952, 5368835030954467343584487095668904428, 5369194330671469532355493295428866571, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352357, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369207086405636985244993161708240896, 5368835030954383226431510980113530881, 5369207086405637889135452773476274834, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352499, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369186170170728423306408167733269187, 5368835030954383226431510980113530881, 5369186170170728423306408167733269138, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535751, 5368835030954383226431532025453281280, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352638, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530015408591708, 5368835030954383226431510980113535751, 5368835030954383226431530015408591708, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530457790218240, 5368835030954383226431510980113535468, 5368835030954383226431530457790222859, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352357, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords13.checked 19001070600727 = true from checked_of_cells (cells := group14_pathCells13) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 3 ≠ 4) eq)

private def group14_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 663696523825, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row9 : LiftReceipt where
  record := ⟨27797163622935, group14_pathWords14,
    [0, 2, 3, 5, 8], 2, 0, [], #[
  5369275697994287546230462193560715264, 5368835030954460813437085002487627776, 5369172939067585239194821812282195968, 5368835030954383226431510980113530881,
  5368835030954383226431529521487347712, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369186170170728423306389128143241216, 5368835030954465203762174545360916859, 5369172939067585239194821812282195968, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369194330671469532355473813457207296, 5368835030954467380477975243088007660, 5369172939067585239194821812272889856, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352357, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531149279952896, 5368835030954383226431510980113530881, 5368835030954383226431531149279957650, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352499, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535751, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352640, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535355, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535468, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352640, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords14.checked 27797163622935 = true from checked_of_cells (cells := group14_pathCells14) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group14_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591218950705, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row10 : LiftReceipt where
  record := ⟨23399117111831, group14_pathWords15,
    [0, 3, 5, 7, 9], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954460794990340928778076160, 5368834951726220693720429308842803200, 5368835030954383226431510980113530881,
  5368835030954383226431529521487347712, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854468608, 5368835030954465203762174545360916858, 5368834951726220693720429308842803200, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530457790218240, 5368835030954383226431510980113535468, 5368835030954383226431529238019510795, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352357, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308871770112, 5368835030954383226431510980113530881, 5368834951726220693720429308842803200, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854468608, 5368835030954383226431510980113530881, 5368834951726220693720429308842803200, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531789230080000, 5368835030954383226431510980113535751, 5368835030954383226431529238019511075, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352639, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530015408591708, 5368835030954383226431510980113535354, 5368835030954383226431529238019510663, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530457790224908, 5368835030954383226431510980113535468, 5368835030954383226431529238019510795, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352359, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords15.checked 23399117111831 = true from checked_of_cells (cells := group14_pathCells15) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group14_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 654825570865, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 517986402835, 0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row11 : LiftReceipt where
  record := ⟨21200093856279, group14_pathWords16,
    [0, 3, 5, 6, 8], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954489258316446662616219648, 5368834951726220693720429308842737664, 5368835030954383226431510980113530881,
  5368835030954383226431529521487347712, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530015408586752, 5368835030954383226431510980113535353, 5368835030954383226431530015408591238, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308833562624, 5368835030954467362031231169378456044, 5368834951726220693720429308833562624, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352357, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531149279952896, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352499, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530015408591555, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535751, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881,
  5368835030954383226431529521487354302, 5368835030954383226431510980113535235, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431530015408591708, 5368835030954383226431510980113535353, 5368835030954383226431530015408591238, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535468, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881,
  5368835030954383226431529521487352690, 5368835030954383226431510980113535235, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords16.checked 21200093856279 = true from checked_of_cells (cells := group14_pathCells16) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group14_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 591218950705, 654888485425, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 517986402835, 591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row12 : LiftReceipt where
  record := ⟨25598140367383, group14_pathWords17,
    [0], 1, 0, [], #[
  5368834951726220693720429308836642816, 5368834951726220693720429308565061632, 5368834951726220693720429308836642816, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8240175116413336722653014962874810368, 8240175116413336722653014962874810368,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8240175116413336722653014962874810368, 8240175116413336722653014962874810368,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8240175116413336722653014962874810368, 8240175116413336722653014962874810368,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8240175116413336722653014962874810368, 8240175116413336722653014962874810368,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords17.checked 25598140367383 = true from checked_of_cells (cells := group14_pathCells17) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, none, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 0, 0, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row13 : LiftReceipt where
  record := ⟨18451314786839, group14_pathWords18,
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 3, 1, [], #[
  5368834951726220693720429308564996096, 5368835030954383207984766906403979264, 5368835030954383226431529229429571584, 5368835030954383226431510980113530881,
  5369176979703874850181863152604479488, 5368835030954463285300790879567544320, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369186090942565890595326496184729600, 5368835030954465185315430471651365239, 5368835030954383226431529229429576069, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369194251443306999644411623880392704, 5368835030954467325137743021959352811, 5368835030954383226431529229429576202, 5368835030954383226431510980113530881,
  5369176979703874850181863152604484132, 5368835030954467325137743021959352868, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954469981468889636134780928, 5368835030954469981468889636134780928, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954463285300790879567549106, 5368835030954471494101903680318018226, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954465185315430471651365570, 5368835030954465185315430471651365239, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530880, 5368835030954383226431529229429571584, 5368835030954383226431510980113530881,
  5368835030954383226431529517192385341, 5368835030954383226431510980113535810, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530011113624411, 5368835030954383226431510980113535351, 5368835030954383226431530011113624411, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530453495250944, 5368835030954383226431510980113535856, 5368835030954383226431530809977541130, 5368835030954383226431510980113530881,
  5368835030954383226431529517192385060, 5368835030954383226431510980113535524, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords18.checked 18451314786839 = true from checked_of_cells (cells := group14_pathCells18) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 3 ≠ 4) eq)

private def group14_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, none, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 0, 0, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 0, 0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row14 : LiftReceipt where
  record := ⟨27247407809047, group14_pathWords19,
    [0, 2, 3, 5, 8], 2, 0, [], #[
  5369275618766125031966124600016764928, 5368835030954460813437085002487627776, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5369176979703874850181863152604479488, 5368835030954463322194279026986651909, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369186090942565890595307460889673728, 5368835030954465185315430471651365239, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369196232147369856252831984802463744, 5368835030954467325137743021959352815, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5369176979703874887075351300023587364, 5368835030954463322194279026986652143, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530880, 5368835030954383226431510980113535613, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535666, 5368835030954383226431510980113535613, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535754, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431529517192385344, 5368835030954383226431510980113535808, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535351, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535471, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431529517192385060, 5368835030954383226431510980113535471, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords19.checked 27247407809047 = true from checked_of_cells (cells := group14_pathCells19) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group14_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, none, some w147, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 0, 591218950705, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row15 : LiftReceipt where
  record := ⟨22849361297943, group14_pathWords20,
    [0, 3, 4, 6, 8], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954460794990340928778076160, 5368835030954383226431529229429571584, 5368835030954383226431510980113530881,
  5368834951726220693720429308833497088, 5368835030954463562001951985210822916, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369186090942565890595326496184729600, 5368835030954465185315430471651365239, 5368835030954383226431529238019510663, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535470, 5368835030954383226431529238019510794, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954469981468889636134780928, 5368835030954470036809121857263440508, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954465185315430471651367180, 5368835030954465185315430471651365239, 5368835030954383226431510980113535367, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113537459, 5368835030954383226431529238019511075, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530011113624411, 5368835030954383226431510980113535351, 5368835030954383226431529238019510663, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535470, 5368835030954383226431529238019510794, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords20.checked 22849361297943 = true from checked_of_cells (cells := group14_pathCells20) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group14_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, none, some w147, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 0, 591218950705, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 0, 591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row16 : LiftReceipt where
  record := ⟨31645454320151, group14_pathWords21,
    [8], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113537220, 5368835030954383226431510980113535612, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords21.checked 31645454320151 = true from checked_of_cells (cells := group14_pathCells21) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w390, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517986402865, 0, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 517986402835, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row17 : LiftReceipt where
  record := ⟨20650338042391, group14_pathWords22,
    [6], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529847904866602, 5368835030954383226431510980113535274, 5368835030954383226431529847904866602, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113535274, 5368835030954383226431510980113535274, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529847904866602, 5368835030954383226431510980113535274, 5368835030954383226431529847904866602, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords22.checked 20650338042391 = true from checked_of_cells (cells := group14_pathCells22) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, none, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 0, 0, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 444690940435, 0, 0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row18 : LiftReceipt where
  record := ⟨19550826414615, group14_pathWords23,
    [0, 5, 6, 7, 8], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368835030954383226431529517192380416, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369186090942565890595326496184729600, 5368835030954465185315430471651365239, 5368835030954383226431530011113625613, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369194330671469513908749217424343040, 5368835030954467325137743021959352812, 5368835030954383226431530457790222858, 5368835030954383226431510980113530881,
  5368835030954383226431529517192385060, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530880, 5368835030954383226431510980113530881, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535666, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535683, 5368835030954383226431510980113530881, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368835030954383226431529517192387006, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431530011113624411, 5368835030954383226431510980113535351, 5368835030954383226431530011113624411, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431530457790224899, 5368835030954383226431510980113535468, 5368835030954383226431530457790222858, 8115683825397525267311429181595387419,
  5368835030954383226431529517192385060, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords23.checked 19550826414615 = true from checked_of_cells (cells := group14_pathCells23) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group14_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, none, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w63, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 0, 0, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 444690940435, 0, 0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row19 : LiftReceipt where
  record := ⟨28346919436823, group14_pathWords24,
    [8], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113537216, 5368835030954383226431510980113530881, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535666, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords24.checked 28346919436823 = true from checked_of_cells (cells := group14_pathCells24) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, none, some w147, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w63, none, some w28, some w2462, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 0, 591218950705, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 444690940435, 0, 591218950675, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row20 : LiftReceipt where
  record := ⟨23948872925719, group14_pathWords25,
    [0], 1, 0, [], #[
  5368834951726220693720429308919742464, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308854403072, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 8115559991779486639890776551337951232
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords25.checked 23948872925719 = true from checked_of_cells (cells := group14_pathCells25) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, some w390, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 517986402865, 0, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 444690940435, 517986402835, 0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row21 : LiftReceipt where
  record := ⟨21749849670167, group14_pathWords26,
    [6], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529847904866602, 5368835030954383226431510980113535274, 5368835030954383226431529847904866602, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113535274, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529847904866602, 5368835030954383226431510980113535274, 5368835030954383226431529847904866602, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords26.checked 21749849670167 = true from checked_of_cells (cells := group14_pathCells26) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 582407496790, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row22 : LiftReceipt where
  record := ⟨17918738842135, group14_pathWords27,
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 3, 1, [], #[
  5368834951726220693720429308564996096, 5368835030954460776543596855068524544, 5369172622154935108350495143267926016, 5368835030954383226431510980113530881,
  5369176821247549766312955735797989376, 5368835030954460776543596855068524544, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369321095731408219695903294533533696, 5368835030954460776543596855068529012, 5369172622154935108350514427671085056, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369194092986981934222248280783454208, 5368835030954460776543596855068529128, 5369172622154935108350514612345639431, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369341061228361814308976867626385408, 5368835030954460776543596855068529272, 5369172622154935108350515544362586766, 5368835030954383226431510980113530881,
  5369176821247549766312955735797994159, 5368835030954463229960558658438894200, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369215722275352921625686844507029504, 5368835030954465628037288240680604020, 5369172622154935108350514427682755214, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  5368835030954383226431531784935112704, 5368835030954383226431510980113535748, 5368835030954383226431531784935117600, 5368835030954383226431510980113530881,
  5368835030954383226431529508602450747, 5368835030954383226431510980113535748, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531784935117657, 5368835030954383226431510980113535348, 5368835030954383226431530260221727520, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords27.checked 17918738842135 = true from checked_of_cells (cells := group14_pathCells27) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 3 ≠ 4) eq)

private def group14_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, none, none, some w6210, some w460, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, none, none, none, none, none, none, none, none, some w4023, none, none,
  none, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords28 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 0, 0, 595245482545, 663696523825, 728121033265, 0, 0,
  0, 298090799890, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444942455365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 522009519190, 582407496790, 650858538070, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row23 : LiftReceipt where
  record := ⟨26714831864343, group14_pathWords28,
    [0, 3, 5, 7, 8], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954460776543596855068524544, 5368834951726220693720429308842606592, 5368835030954383226431510980113530881,
  5369176821247549766312955735797989376, 5368835030954463229960558658438893829, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854272000, 5368835030954465628037288240680604020, 5368834951726220693720429308842868736, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530444905316352, 5368835030954383226431510980113535464, 5368835030954383226431530444905320967, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531162164854784, 5368835030954383226431510980113535608, 5368835030954383226431531162164859534, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535748, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881,
  5368835030954383226431529508602450752, 5368835030954383226431510980113535808, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535348, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords28.checked 26714831864343 = true from checked_of_cells (cells := group14_pathCells28) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group14_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591218950705, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 590460560470, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row24 : LiftReceipt where
  record := ⟨22316785353239, group14_pathWords29,
    [5], 1, 0, [], #[
  0, 0, 0, 0,
  5369176821247549766312955735797993670, 5368835030954463229960558658438893828, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  0, 0, 0, 0,
  5368835030954383226431529508602450751, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords29.checked 22316785353239 = true from checked_of_cells (cells := group14_pathCells29) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, some w5339, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 582410912305, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 590400918085,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 582407496790, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row25 : LiftReceipt where
  record := ⟨20117762097687, group14_pathWords30,
    [0], 1, 0, [], #[
  5368834951726220693720429308836380672, 5368834951726220693720429308565061632, 5368834951726220693720429308836380672, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308836380672, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords30.checked 20117762097687 = true from checked_of_cells (cells := group14_pathCells30) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, none, some w19610, some w6210, some w460, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, some w15611, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, none, none, none, none, none, none, none, none, some w4023, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords31 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 0, 522012934705, 595245482545, 663696523825, 728121033265, 0, 0,
  0, 298090799890, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522012934675, 595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444942455365, 0, 590400918085,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 522009519190, 582407496790, 650858538070, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row26 : LiftReceipt where
  record := ⟨28913855119895, group14_pathWords31,
    [0], 1, 0, [], #[
  5368834951726220693720429308836380672, 5368834951726220693720429308565061632, 5368834951726220693720429308836380672, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272,
  9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272, 9984786861287237881324352724390838272
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords31.checked 28913855119895 = true from checked_of_cells (cells := group14_pathCells31) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 591218950705, 654888485425, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 590400918085,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 590460560470, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row27 : LiftReceipt where
  record := ⟨24515808608791, group14_pathWords32,
    [0], 1, 0, [], #[
  5368834951726220693720429308836380672, 5368834951726220693720429308565061632, 5368834951726220693720429308836380672, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  9652479862263637660625050293625880576, 9652479862263637660625050293625880576, 9652479862263637660625050293625880576, 9652479862263637660625050293625880576,
  9652479862263637660625050293625880576, 9652479862263637660625050293625880576, 9652479862263637660625050293625880576, 9652479862263637660625050293625880576,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  9652479862263637660625050293625880576, 9652479862263637660625050293625880576, 9652479862263637660625050293625880576, 9652479862263637660625050293625880576,
  9652479862263637660625050293625880576, 9652479862263637660625050293625880576, 9652479862263637660625050293625880576, 9652479862263637660625050293625880576
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords32.checked 24515808608791 = true from checked_of_cells (cells := group14_pathCells32) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 582407496790, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row28 : LiftReceipt where
  record := ⟨19018250469911, group14_pathWords33,
    [0, 3, 5, 7, 9], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954460776543596855068524544, 5368834951726220693720429308842606592, 5368835030954383226431510980113530881,
  5368835030954383226431529508602445824, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854272000, 5368835030954465203762174545360916852, 5368834951726220693720429308854272000, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369194092986981934222248280783454208, 5368835030954383226431510980113530881, 5369172622154935108350514612345639431, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308871639040, 5368835030954383226431510980113530881, 5368834951726220693720429308871639040, 5368835030954383226431510980113530881,
  5368835030954383226431529508602450607, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854272000, 5368835030954383226431510980113530881, 5368834951726220693720429308854272000, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  5368835030954383226431531784935112704, 5368835030954383226431510980113535748, 5368835030954383226431541238158136096, 5368835030954383226431510980113530881,
  5368835030954383226431529508602452414, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530015408591708, 5368835030954383226431510980113535348, 5368835030954383226431530015408591708, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords33.checked 19018250469911 = true from checked_of_cells (cells := group14_pathCells33) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group14_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, none, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 0, 590395777825, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 590395777810, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 582407496790, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row29 : LiftReceipt where
  record := ⟨18468494656023, group14_pathWords34,
    [7], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954466384353795262772220317, 5368835030954466384353795262772220317, 5368835030954383226431510980113535389, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords34.checked 18468494656023 = true from checked_of_cells (cells := group14_pathCells34) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, some w19421, none, none, some w2093, some w152, some w11, none, none,
  none, some w2509, none, none, none, some w2092, some w151, none, none, none, none, none,
  some w15538, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, none, none, none, none, none, none, none, none, some w4023, none, none,
  none, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords35 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 371406291505, 0, 0, 590395777825, 654820287265, 728121033265, 0, 0,
  0, 298090799890, 0, 0, 0, 590395777810, 654820287250, 0, 0, 0, 0, 0,
  371406291475, 0, 0, 595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444942455365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 522009519190, 582407496790, 650858538070, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row30 : LiftReceipt where
  record := ⟨27264587678231, group14_pathWords35,
    [7], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113535389, 5368835030954383226431510980113535389, 5368835030954383226431510980113535389, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099,
  9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099, 9984939217043788284734407112097204099
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords35.checked 27264587678231 = true from checked_of_cells (cells := group14_pathCells35) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group14_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, none, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group14_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 0, 590395777825, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 590395777810, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 590460560470, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group14_row31 : LiftReceipt where
  record := ⟨22866541167127, group14_pathWords36,
    [7], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113535389, 5368835030954383226431510980113535389, 5368835030954383226431510980113535389, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467,
  9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group14_pathWords36.checked 22866541167127 = true from checked_of_cells (cells := group14_pathCells36) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

def liftRows0 : List LiftReceipt := [group14_row0, group14_row1, group14_row2, group14_row3, group14_row4, group14_row5, group14_row6, group14_row7, group14_row8, group14_row9, group14_row10, group14_row11, group14_row12, group14_row13, group14_row14, group14_row15, group14_row16, group14_row17, group14_row18, group14_row19, group14_row20, group14_row21, group14_row22, group14_row23, group14_row24, group14_row25, group14_row26, group14_row27, group14_row28, group14_row29, group14_row30, group14_row31]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group15_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 581592879685,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row0 : LiftReceipt where
  record := ⟨17910148907543, group15_pathWords0,
    [0, 3, 5, 7, 9], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954460758096852781358972928, 5368834951726220693720429308842541056, 5368835030954383226431510980113530881,
  5369176742019387233601874064249520128, 5368835030954460758096852781358977282, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854206464, 5368835030954460758096852781358977395, 5368834951726220693720429308842541056, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369194013758819401511166609234984960, 5368835030954460758096852781358977511, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369176742019391291885570280350880289, 5368835030954460758096852781358977282, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308871573504, 5368835030954460758096852781358977655, 5368834951726220693720429308842541056, 5368835030954383226431510980113530881,
  5369176742019395442402986864999994030, 5368835030954460758096852781358977282, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854206464, 5368835030954460758096852781358977395, 5368834951726220693720429308842541056, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531780640145408, 5368835030954383226431510980113535747, 5368835030954383226431531780640150303, 5368835030954383226431510980113530881,
  5368835030954383226431529504307483450, 5368835030954383226431510980113535234, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530440610354029, 5368835030954383226431510980113535463, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529504307483169, 5368835030954383226431510980113535234, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords0.checked 17910148907543 = true from checked_of_cells (cells := group15_pathCells0) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group15_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, none, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords1 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 0, 0, 591218950705, 0, 728121033265, 0, 0,
  0, 298123240210, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 453247177285, 0, 590149259845,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row1 : LiftReceipt where
  record := ⟨22308195418647, group15_pathWords1,
    [0, 3, 5, 7, 9], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954460758096852781358972928, 5368834951726220693720429308842541056, 5368835030954383226431510980113530881,
  5369176742019417504708899021623721984, 5368835030954460758096852781358977282, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854206464, 5368835030954460758096852781358977395, 5368834951726220693720429308842541056, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530440610349056, 5368835030954383226431510980113535463, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529504307483169, 5368835030954383226431510980113535234, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308871573504, 5368835030954460758096852781358977655, 5368834951726220693720429308842541056, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854206464, 5368835030954465222208918619070468467, 5368834951726220693720429308842541056, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531780640145408, 5368835030954383226431510980113537459, 5368835030954383226431529238019511071, 5368835030954383226431510980113530881,
  5368835030954383226431529504307483450, 5368835030954383226431510980113535234, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530440610354029, 5368835030954383226431510980113535463, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529504307483169, 5368835030954383226431510980113535234, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords1.checked 22308195418647 = true from checked_of_cells (cells := group15_pathCells1) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group15_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 517923344965, 581592879685,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row2 : LiftReceipt where
  record := ⟨20109172163095, group15_pathWords2,
    [6], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529843609899305, 5368835030954383226431510980113535273, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529843609899305, 5368835030954383226431510980113535273, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9486471112604784813421612997296719651, 9486471112604784813421612997296719651, 9486471112604784813421612997296719651, 9486471112604784813421612997296719651,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9486471112604784813421612997296719651, 9486471112604784813421612997296719651, 9486471112604784813421612997296719651, 9486471112604784813421612997296719651
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords2.checked 20109172163095 = true from checked_of_cells (cells := group15_pathCells2) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, none, some w390, some w147, some w3882, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, some w3871, some w214,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords3 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 0, 517986402865, 591218950705, 654888485425, 728121033265, 0, 0,
  0, 298123240210, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 453247177285, 517923344965, 590149259845,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row3 : LiftReceipt where
  record := ⟨24507218674199, group15_pathWords3,
    [0], 1, 0, [], #[
  5368834951726220693720429308836642816, 5368834951726220693720429308565061632, 5368834951726220693720429308836642816, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640, 8489405365681036888177491785948528640,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  9486326362751837550275399078243401728, 9486326362751837550275399078243401728, 9486326362751837550275399078243401728, 9486326362751837550275399078243401728,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  9486326362751837550275399078243401728, 9486326362751837550275399078243401728, 9486326362751837550275399078243401728, 9486326362751837550275399078243401728,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  9486326362751837550275399078243401728, 9486326362751837550275399078243401728, 9486326362751837550275399078243401728, 9486326362751837550275399078243401728,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  9486326362751837550275399078243401728, 9486326362751837550275399078243401728, 9486326362751837550275399078243401728, 9486326362751837550275399078243401728
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords3.checked 24507218674199 = true from checked_of_cells (cells := group15_pathCells3) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w1457, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, none,
  some w513, none, some w122, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581593023025, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517918568740, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 581592879685,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row4 : LiftReceipt where
  record := ⟨19009660535319, group15_pathWords4,
    [7], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431530354711007648, 5368835030954383226431510980113535392, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529504307483040, 5368835030954383226431510980113535234, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431530354711007648, 5368835030954383226431510980113535392, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529504307483040, 5368835030954383226431510980113535234, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords4.checked 19009660535319 = true from checked_of_cells (cells := group15_pathCells4) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, some w3080, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, some w578, none, some w28, none, some w0, none, none, none, none, some w635, none,
  some w513, none, some w122, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords5 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 453247320625, 0, 591218950705, 0, 728121033265, 0, 0,
  0, 298123240210, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 453247320595, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  517918568740, 0, 654820651300, 0, 0, 0, 0, 0, 0, 453247177285, 0, 590149259845,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row5 : LiftReceipt where
  record := ⟨23407707046423, group15_pathWords5,
    [7], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431530354711007648, 5368835030954383226431510980113535392, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529504307483040, 5368835030954383226431510980113535234, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431530457790222752, 5368835030954383226431510980113535463, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529504307483169, 5368835030954383226431510980113535234, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords5.checked 23407707046423 = true from checked_of_cells (cells := group15_pathCells5) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2089, none, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517918204705, 0, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 517918204690, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 581592879685,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row6 : LiftReceipt where
  record := ⟨18459904721431, group15_pathWords6,
    [0], 1, 0, [], #[
  5368834951726220693720429308835987456, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833562624, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords6.checked 18459904721431 = true from checked_of_cells (cells := group15_pathCells6) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w15541, none, some w2089, some w147, some w152, some w11, none, none,
  none, some w625, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w13306, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords7 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 371925336625, 0, 517918204705, 591218950705, 654820287265, 728121033265, 0, 0,
  0, 298123240210, 0, 0, 517918204690, 0, 654820287250, 0, 0, 0, 0, 0,
  371925336595, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 453247177285, 0, 590149259845,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row7 : LiftReceipt where
  record := ⟨22857951232535, group15_pathWords7,
    [0], 1, 0, [], #[
  5368834951726220693720429308835987456, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords7.checked 22857951232535 = true from checked_of_cells (cells := group15_pathCells7) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 581592879685,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 582407496790, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row8 : LiftReceipt where
  record := ⟨17927328776727, group15_pathWords8,
    [6], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  5369318877342970751261696158838100250, 5368835030954460758096852781358977395, 5369172622154935108350514427671025676, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5369215722275352921625686844506970374, 5368835030954465609590544166971052403, 5369172622154935108350514427671024270, 5368835030954383226431510980113530881,
  7160286625222768613961907128227792227, 7160286625222768613961907128227792227, 7160286625222768613961907128227792227, 7160286625222768613961907128227792227,
  0, 0, 0, 0,
  0, 0, 0, 0,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7160286625222768613961907128227792227, 7160286625222768613961907128227792227, 7160286625222768613961907128227792227, 7160286625222768613961907128227792227,
  0, 0, 0, 0,
  0, 0, 0, 0,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords8.checked 17927328776727 = true from checked_of_cells (cells := group15_pathCells8) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, none, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords9 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 0, 0, 591218950705, 0, 728121033265, 0, 0,
  0, 298123240210, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 453247177285, 0, 590149259845,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 590460560470, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row9 : LiftReceipt where
  record := ⟨22325375287831, group15_pathWords9,
    [7], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431530440610355299, 5368835030954383226431510980113535463, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467,
  9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467, 9652627147417785970525877702230214467
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords9.checked 22325375287831 = true from checked_of_cells (cells := group15_pathCells9) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, some w5339, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3871, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 582410912305, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 517923344965, 590400918085,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 582407496790, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row10 : LiftReceipt where
  record := ⟨20126352032279, group15_pathWords10,
    [7], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431530440610355283, 5368835030954383226431510980113535463, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  9486471112604784813421612997296719651, 9486471112604784813421612997296719651, 9486471112604784813421612997296719651, 9486471112604784813421612997296719651,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  9486471112604784813421612997296719651, 9486471112604784813421612997296719651, 9486471112604784813421612997296719651, 9486471112604784813421612997296719651
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords10.checked 20126352032279 = true from checked_of_cells (cells := group15_pathCells10) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row11 : LiftReceipt where
  record := ⟨17905853940247, group15_pathWords11,
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 3, 1, [], #[
  5368834951726220693720429308564996096, 5368835030954383207984766906403979264, 5369298674161416682888364321306312704, 5368835030954383226431510980113530881,
  5369176662791224700890792392701050880, 5368835030954463193067070511019790593, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369185932486240825173163153087528960, 5368835030954465148421942324232262002, 5369185932486240825173163153087528960, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369193934530656868800084937686515712, 5368835030954383226431510980113530881, 5369195915234719725408524776285278726, 5368835030954383226431510980113530881,
  5369176662791224700890792392701055520, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369340982000199300044639273775792128, 5368835030954470387297259257744921206, 5369298674161534723603719468239618048, 5368835030954383226431510980113530881,
  5369176662791224700890792392701055661, 5368835030954463506661719764082168065, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369185932486240825173163153087528960, 5368835030954465148421942324232262002, 5369185932486240825173163153087533769, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535746, 5368835030954383226431531995388515102, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530002523689816, 5368835030954383226431510980113535346, 5368835030954383226431530002523689758, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530436315386732, 5368835030954383226431510980113530881, 5368835030954383226431530792797671942, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords11.checked 17905853940247 = true from checked_of_cells (cells := group15_pathCells11) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 3 ≠ 4) eq)

private def group15_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591218950705, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 589821983350, 654885069910, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row12 : LiftReceipt where
  record := ⟨22303900451351, group15_pathWords12,
    [5], 1, 0, [], #[
  0, 0, 0, 0,
  5369176662791224700890792392701055173, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords12.checked 22303900451351 = true from checked_of_cells (cells := group15_pathCells12) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, none, some w390, some w3875, none, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords13 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 0, 517986402865, 581608751665, 0, 728121033265, 0, 0,
  0, 298910655250, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row13 : LiftReceipt where
  record := ⟨20104877195799, group15_pathWords13,
    [0, 2, 3, 5, 8], 2, 0, [], #[
  5369274905712662403587086258121211904, 5368835030954489239869702588906668032, 5369274905712741060503816555927044096, 5368835030954383226431510980113530881,
  5369176662791224700890792392701050880, 5368835030954463506661719764082168065, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431529500012515872, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369207165633799517956074833256775680, 5368835030954470018362377783553888886, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369176662791231526186099665235153581, 5368835030954463506661719764082168065, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530002523691284, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535746, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords13.checked 20104877195799 = true from checked_of_cells (cells := group15_pathCells13) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group15_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row14 : LiftReceipt where
  record := ⟨19005365568023, group15_pathWords14,
    [0, 3, 5, 7, 9], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954489221422958515197116416, 5368834951726220693720429308946612224, 5368835030954383226431510980113530881,
  5368835030954383226431529500012511232, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854140928, 5368835030954465148421942324232262002, 5368834951726220693720429308854140928, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369194330671469440121772905406267392, 5368835030954383226431510980113530881, 5369194330671469440121772926881108486, 5368835030954383226431510980113530881,
  5368835030954383226431529500012515872, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308871770112, 5368835030954383226431510980113530881, 5368834951726220693720429308871770112, 5368835030954383226431510980113530881,
  5368835030954383226431529500012516013, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854140928, 5368835030954383226431510980113530881, 5368834951726220693720429308854140928, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431539180868796416, 5368835030954383226431510980113535746, 5368835030954383226431531995388515102, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530002523689816, 5368835030954383226431510980113535746, 5368835030954383226431530002523689758, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530457790223212, 5368835030954383226431510980113530881, 5368835030954383226431530457790222854, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords14.checked 19005365568023 = true from checked_of_cells (cells := group15_pathCells14) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group15_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, some w231, some w390, some w3875, some w3318, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, some w3194, some w1909, some w0, none, none, none, none, some w3866, some w1983,
  some w4640, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords15 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 444690940465, 517986402865, 581608751665, 654825570865, 728121033265, 0, 0,
  0, 298910655250, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 517986402835, 581608751635, 654825570835, 728121033235, 0, 0, 0, 0, 384523972900, 444686020900,
  517902840100, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row15 : LiftReceipt where
  record := ⟨21204388823575, group15_pathWords15,
    [0, 2, 3, 5, 8], 2, 0, [], #[
  5369274905712662403587086258121211904, 5368835030954489239869702588906668032, 5369274905712789483207010043500036096, 5368835030954383226431510980113530881,
  5368835030954383226431529500012511232, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431529500012515872, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431531149279952896, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529500012516013, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530002523689667, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535746, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords15.checked 21204388823575 = true from checked_of_cells (cells := group15_pathCells15) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group15_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, none, some w4030, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, none, some w151, none, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 581525193265, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 444685656850, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 0, 581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row16 : LiftReceipt where
  record := ⟨18455609754135, group15_pathWords16,
    [0, 3, 5, 7, 8], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368835030954489184529470367778013184, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881,
  5368835030954463193067070511019786240, 5368835030954463506661719764082168065, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854140928, 5368835030954465148421942324232262002, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431530436315381760, 5368835030954383226431510980113530881, 5368835030954383226431530792797671942, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535520, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954469981468889636134780928, 5368835030954470387297259257744921206, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954471401868183311770260141, 5368835030954463506661719764082168065, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954465148421942324232263948, 5368835030954465148421942324232262007, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535746, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368835030954383226431510980113535351, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431541375597089644, 5368835030954383226431510980113530881, 5368835030954383226431530809977541126, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords16.checked 18455609754135 = true from checked_of_cells (cells := group15_pathCells16) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group15_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, some w10392, some w2004, some w390, some w3875, some w152, some w11, none, none,
  none, some w3178, none, some w2003, none, none, some w151, none, none, none, none, none,
  some w10391, none, some w205, some w3194, none, some w0, none, none, none, none, some w3866, none,
  some w4640, some w172, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords17 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 384523977265, 444685656865, 517986402865, 581608751665, 654820287265, 728121033265, 0, 0,
  0, 298910655250, 0, 444685656850, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  384523977235, 0, 517986402835, 581608751635, 0, 728121033235, 0, 0, 0, 0, 384523972900, 0,
  517902840100, 581525188900, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row17 : LiftReceipt where
  record := ⟨20654633009687, group15_pathWords17,
    [6], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529847904866602, 5368835030954383226431510980113530881, 5368835030954383226431529847904866602, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113535274, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529847904866602, 5368835030954383226431510980113530881, 5368835030954383226431529847904866602, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords17.checked 20654633009687 = true from checked_of_cells (cells := group15_pathCells17) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, none, some w4030, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, none, some w151, none, none, none, none, none,
  some w195, some w63, none, some w2401, some w2462, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 581525193265, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 0, 444685656850, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 444690940435, 0, 581525193235, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row18 : LiftReceipt where
  record := ⟨19555121381911, group15_pathWords18,
    [0, 2, 3, 5, 8], 2, 0, [], #[
  5369374970881917919445466904130486272, 5368835030954509937116553291023581184, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530880, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369185932486240825173144126382407680, 5368835030954465148421942324232262007, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535520, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530880, 5368835030954383226431510980113530881, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535661, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535683, 5368835030954383226431510980113530881, 5368835030954383226431510980113535633, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535746, 5368835030954383226431510975818563584, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535746, 5368835030954383226431510975818563584, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510975818563584, 5368835030954383226431510980113530881, 5368835030954383226431510975818563584, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords18.checked 19555121381911 = true from checked_of_cells (cells := group15_pathCells18) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group15_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, some w10392, some w2004, some w390, some w3875, some w152, some w11, none, none,
  none, some w3178, none, some w2003, none, none, some w151, none, none, none, none, none,
  some w10391, some w63, some w205, some w3194, some w1909, some w0, none, none, none, none, some w3866, some w1983,
  some w4640, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords19 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 384523977265, 444685656865, 517986402865, 581608751665, 654820287265, 728121033265, 0, 0,
  0, 298910655250, 0, 444685656850, 0, 0, 654820287250, 0, 0, 0, 0, 0,
  384523977235, 444690940435, 517986402835, 581608751635, 654825570835, 728121033235, 0, 0, 0, 0, 384523972900, 444686020900,
  517902840100, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  654825427525, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row19 : LiftReceipt where
  record := ⟨21754144637463, group15_pathWords19,
    [6], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529847904866602, 5368835030954383226431510980113530881, 5368835030954383226431529847904866602, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113535274, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431529847904866602, 5368835030954383226431510980113530881, 5368835030954383226431529847904866602, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8240300851507276135139627710295508531, 8240300851507276135139627710295508531,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords19.checked 21754144637463 = true from checked_of_cells (cells := group15_pathCells19) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 582407496790, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row20 : LiftReceipt where
  record := ⟨17923033809431, group15_pathWords20,
    [0], 1, 0, [], #[
  5368834951726220693720429308835397632, 5368834951726220693720429308565061632, 5368834951726220693720429308835397632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308835397632, 5368834951726220693720429308565061632, 5368834951726220693720429308835397632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833562624, 5368834951726220693720429308565061632, 5368834951726220693720429308833562624, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308835397632, 5368834951726220693720429308565061632, 5368834951726220693720429308835397632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308835397632, 5368834951726220693720429308565061632, 5368834951726220693720429308835397632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400,
  7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400, 7658637868122036336429235709036134400
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords20.checked 17923033809431 = true from checked_of_cells (cells := group15_pathCells20) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 582407496790, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row21 : LiftReceipt where
  record := ⟨19022545437207, group15_pathWords21,
    [5], 1, 0, [], #[
  0, 0, 0, 0,
  5368835030954383226431529500012517165, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431529500012516013, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  0, 0, 0, 0,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords21.checked 19022545437207 = true from checked_of_cells (cells := group15_pathCells21) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 581592879685,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row22 : LiftReceipt where
  record := ⟨17914443874839, group15_pathWords22,
    [0], 1, 0, [], #[
  5368834951726220693720429308835201024, 5368834951726220693720429308565061632, 5368834951726220693720429308835201024, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308835201024, 5368834951726220693720429308565061632, 5368834951726220693720429308835201024, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833562624, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308835201024, 5368834951726220693720429308565061632, 5368834951726220693720429308835201024, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 6910947120318935839855805239814979584, 6910947120318935839855805239814979584,
  5368834951726220693720429308835201024, 5368834951726220693720429308565061632, 5368834951726220693720429308835201024, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 6910947120318935839855805239814979584, 6910947120318935839855805239814979584,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 6910947120318935839855805239814979584, 6910947120318935839855805239814979584,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 6910947120318935839855805239814979584, 6910947120318935839855805239814979584,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 6910947120318935839855805239814979584, 6910947120318935839855805239814979584,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 6910947120318935839855805239814979584, 6910947120318935839855805239814979584,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 6910947120318935839855805239814979584, 6910947120318935839855805239814979584,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 6910947120318935839855805239814979584, 6910947120318935839855805239814979584
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords22.checked 17914443874839 = true from checked_of_cells (cells := group15_pathCells22) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w1457, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w1983,
  some w513, some w11708, some w122, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581593023025, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  517918568740, 581588103460, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 581592879685,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row23 : LiftReceipt where
  record := ⟨19013955502615, group15_pathWords23,
    [7], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431530354711007648, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529500012515744, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 6911052573003266878305510070827550003, 6911052573003266878305510070827550003,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 6911052573003266878305510070827550003, 6911052573003266878305510070827550003,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 9403393095198284234869480644829972243, 9403393095198284234869480644829972243
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords23.checked 19013955502615 = true from checked_of_cells (cells := group15_pathCells23) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 581592879685,
  0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 582407496790, 0, 700386220150,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row24 : LiftReceipt where
  record := ⟨17931623744023, group15_pathWords24,
    [7], 1, 0, [], #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5369194092986981897328760129069389881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 6911052573003266878305510070827550003, 6911052573003266878305510070827550003,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 6911052573003266878305510070827550003, 6911052573003266878305510070827550003,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675,
  7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675, 7658754729661772085274701243028276675
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords24.checked 17931623744023 = true from checked_of_cells (cells := group15_pathCells24) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 0, 0, 581519909650, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 700386477925, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row25 : LiftReceipt where
  record := ⟨17903706456599, group15_pathWords25,
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 3, 1, [], #[
  5368834951726220693720429308564996096, 5368835030954383207984766906403979264, 5369171433732497375938705407125094400, 5368835030954383226431510980113530881,
  5369176583563062168179710721152581632, 5368835030954463174620326437310234624, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369185853258078292462081481538994176, 5368835030954465129975198250522710385, 5369171433732497375938705407125098882, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954467232904022653411590144, 5368835030954467232904022653411594726, 5368835030954461809561264982803419653, 5368835030954383226431510980113530881,
  5368835030954463174620326437310239263, 5368835030954463174620326437310239263, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369340902772036785780301680231841792, 5368835030954470534871211847421329408, 5369171433732497375938705407125099149, 5368835030954383226431510980113530881,
  5369178405810799996259475372663444140, 5368835030954463174620326437310239404, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369185853258078292462081481538994176, 5368835030954465129975198250522710385, 5369171433732497375938705407125098882, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510975818563584, 5368835030954383226431510980113535745, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529495717548857, 5368835030954383226431510980113535745, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529998228722519, 5368835030954383226431510980113535345, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535851, 5368835030954383226431510980113535745, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535519, 5368835030954383226431510980113535530, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords25.checked 17903706456599 = true from checked_of_cells (cells := group15_pathCells25) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 3 ≠ 4) eq)

private def group15_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w11, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0, 728121033265, 0, 0,
  0, 298089816850, 0, 435025322770, 0, 589574939410, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 589519103845,
  0, 700386477925, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row26 : LiftReceipt where
  record := ⟨22301752967703, group15_pathWords26,
    [5], 1, 0, [], #[
  0, 0, 0, 0,
  5368835030954462381410331267799519428, 5368835030954462381410331267799519428, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113535172, 5368835030954383226431510980113535172, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113535172, 5368835030954383226431510980113535172, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113535172, 5368835030954383226431510980113535236, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords26.checked 22301752967703 = true from checked_of_cells (cells := group15_pathCells26) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, none, some w3432, some w70, none, some w11, none, none,
  none, some w2, some w3552, none, some w3431, some w69, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4639, none,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0, 728121033265, 0, 0,
  0, 298089816850, 363335164690, 0, 517884781330, 581519909650, 0, 0, 0, 0, 0, 0,
  0, 0, 517986402835, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 517881281125, 0,
  654825427525, 700386477925, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row27 : LiftReceipt where
  record := ⟨20102729712151, group15_pathWords27,
    [0], 1, 0, [], #[
  5368834951726220693720429308836315136, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308836315136, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308833497088, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368834951726220693720429308565061632
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords27.checked 20102729712151 = true from checked_of_cells (cells := group15_pathCells27) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w11, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords28 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0, 728121033265, 0, 0,
  0, 315804197650, 0, 444684673810, 0, 581519909650, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 700386477925, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row28 : LiftReceipt where
  record := ⟨19003218084375, group15_pathWords28,
    [0, 4, 5, 7, 8], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368834951726220693720429308565061632, 5369171433732497375938705407125094400, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530880, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854075392, 5368834951726220693720429308565061632, 5369171433732497375938705407125098882, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530880, 5368835030954383226431510980113535468, 5368835030954383226431510980113535493, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535519, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369207086405667828201084404078542848, 5368835030954383226431510980113530881, 5369171433732497375938705407125099149, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535660, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369185853258078292462081481538998979, 5368835030954383226431510980113530881, 5369171433732497375938705407125098882, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113537466, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535851, 5368835030954383226431510980113535468, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535851, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords28.checked 19003218084375 = true from checked_of_cells (cells := group15_pathCells28) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group15_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w1134, none, some w11, none, none,
  none, some w516, none, some w601, none, some w1133, none, none, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords29 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 589574939425, 0, 728121033265, 0, 0,
  0, 315804197650, 0, 444684673810, 0, 589574939410, 0, 0, 0, 0, 0, 0,
  0, 444690940435, 0, 591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 589519103845,
  0, 700386477925, 0, 0, 0, 0, 0, 0, 517982987350, 0, 654885069910, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row29 : LiftReceipt where
  record := ⟨23401264595479, group15_pathWords29,
    [5], 1, 0, [], #[
  0, 0, 0, 0,
  5368835030954383226431510980113535172, 5368835030954383226431510980113535172, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113535172, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113535172, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113535527, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  0, 0, 0, 0,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords29.checked 23401264595479 = true from checked_of_cells (cells := group15_pathCells29) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 1 ≠ 4) eq)

private def group15_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, none, none, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, none, some w69, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 0, 0, 581519909665, 654820287265, 728121033265, 0, 0,
  0, 298089816850, 371390194450, 0, 0, 581519909650, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 700386477925, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row30 : LiftReceipt where
  record := ⟨18453462270487, group15_pathWords30,
    [0, 4, 5, 6, 7], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368834951726220693720429308565061632, 5368835030954383226431510980113530880, 5368835030954383226431510980113530881,
  5369176979703874739501398688872333312, 5368835030954463174620326437310240667, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5369185853258078292462081481538994176, 5368835030954465129975198250522710385, 5368835030954383226431510980113535362, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954467232904022653411590144, 5368835030954467232904022653411596420, 5368835030954383226431510980113535493, 5368835030954383226431510980113530881,
  5368835030954463174620326437310239263, 5368835030954463174620326437310239268, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368835030954383226431510980113535629, 5368835030954383226431510980113530881,
  5368835030954463174620326437310239404, 5368835030954463174620326437310239404, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954465129975198250522712332, 5368835030954465129975198250522710385, 5368835030954383226431510980113535362, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529517192387002, 5368835030954383226431510980113535745, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431529998228722523, 5368835030954383226431510980113535345, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535851, 5368835030954383226431510980113535745, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535524, 5368835030954383226431510980113535524, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 9361711238117987467513160666706542592, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords30.checked 18453462270487 = true from checked_of_cells (cells := group15_pathCells30) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

private def group15_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, some w1713, some w602, none, some w70, some w152, some w11, none, none,
  none, some w516, some w1712, some w601, none, some w69, some w151, none, none, none, none, none,
  some w195, some w63, none, some w945, some w2462, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group15_pathWords31 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 371390194465, 444684673825, 0, 581519909665, 654820287265, 728121033265, 0, 0,
  0, 315804197650, 371390194450, 444684673810, 0, 581519909650, 654820287250, 0, 0, 0, 0, 0,
  371390562835, 444690940435, 0, 581526176275, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0, 444690797125, 0, 0,
  0, 700386477925, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700386207625
]⟩

private def group15_row31 : LiftReceipt where
  record := ⟨19552973898263, group15_pathWords31,
    [0, 4, 5, 7, 8], 2, 0, [], #[
  5368834951726220693720429308564996096, 5368834951726220693720429308565061632, 5368835030954383226431510980113530880, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530880, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308854075392, 5368834951726220693720429308565061632, 5368835030954383226431510980113535362, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530880, 5368835030954383226431510980113535468, 5368835030954383226431510980113535493, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535524, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530880, 5368835030954383226431510980113530881, 5368835030954383226431510980113535629, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535660, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113535683, 5368835030954383226431510980113530881, 5368835030954383226431510980113535362, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113537466, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368834951726220693720429308565061632, 5368834951726220693720429308565061632, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113535851, 5368835030954383226431510980113535468, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113535524, 5368835030954383226431510980113535235, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 5368835030954383226431510980113530881, 8115683825397525267311429181595387419,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539,
  5368835030954383226431510980113530881, 9361854086495033945593414468596598539, 5368835030954383226431510980113530881, 9361854086495033945593414468596598539
]⟩
  checked := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, (show group15_pathWords31.checked 19552973898263 = true from checked_of_cells (cells := group15_pathCells31) (by decide) (by decide +kernel))⟩, by decide +kernel⟩, by decide +kernel⟩
  paired := by
    intro eq
    exact False.elim ((by decide : 2 ≠ 4) eq)

def liftRows1 : List LiftReceipt := [group15_row0, group15_row1, group15_row2, group15_row3, group15_row4, group15_row5, group15_row6, group15_row7, group15_row8, group15_row9, group15_row10, group15_row11, group15_row12, group15_row13, group15_row14, group15_row15, group15_row16, group15_row17, group15_row18, group15_row19, group15_row20, group15_row21, group15_row22, group15_row23, group15_row24, group15_row25, group15_row26, group15_row27, group15_row28, group15_row29, group15_row30, group15_row31]

end RamseyC11.CliqueProfiles.Ear3Length8
end
