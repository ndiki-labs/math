module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

import all RamseyC11.EightEdgeEars.Part04Segment009


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group19_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w13376, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w66, none, some w416,
  none, some w154, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, none, some w902, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, none, some w917, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w2290, some w15194, none, none, none, none,
  none, none, some w1617, some w168, some w2675, some w1520, none, some w1196, none, none, none, none,
  none, some w1870, some w12942, some w15217, some w1182, some w15473, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w9129, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12552, some w14656, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group19_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 582407706145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 0, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  32373892419, 36400424259, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32651683412, 36349550900, 0, 45507551540, 0, 0, 0, 0,
  0, 27810468677, 32369677125, 36899525445, 40926057285, 45489460037, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2036679457,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023104820, 2306220340, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group19_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18064767732263, group19_pathWords0, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group19_pathWords0.checked 18064767732263 = true from checked_of_cells (cells := group19_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3303,
  some w112, none, some w122, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w987, some w275, none,
  some w353, some w41, none, none, some w436, some w51, some w15, some w11336, some w289, none, some w363, some w1132,
  none, none, none, none, none, some w12879, some w424, none, some w16, some w1251, none, none,
  none, none, some w73, some w3657, some w18509, some w502, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, some w4371, some w1069, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, some w6393, none, none, none, none, none, none, none, some w2064, none, some w9988,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11091
]
private def group19_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690928420,
  508292641060, 0, 654820651300, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27793183777, 31768290081, 0,
  40926290721, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793183026, 31768290066,
  0, 40926290706, 45507563826, 0, 0, 0, 0, 0, 27793183011,
  32374080019, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27788980516, 32374068004, 36345360676, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41391577206, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 1736811297, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1736811282,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736774436
]⟩

private def group19_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104155223, group19_pathWords1, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group19_pathWords1.checked 19001104155223 = true from checked_of_cells (cells := group19_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, some w148, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w2157,
  some w145, some w19636, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w291, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w3823, some w2491, none, some w3160, none, some w363, none,
  none, none, none, some w134, none, some w1321, some w424, some w3404, some w16, some w3070, none, none,
  none, none, some w4772, some w22, some w7359, some w3845, some w1325, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, some w19153, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w17583, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24479
]
private def group19_pathWords2 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 581519448625, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444682287700,
  517985415460, 581482748500, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18630611505, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 18630611475, 0, 27793183779,
  32374080019, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 24319058724,
  27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 44395735431, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2309317409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309317412
]⟩

private def group19_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607475735, group19_pathWords2, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords2.checked 19001607475735 = true from checked_of_cells (cells := group19_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w983, some w2453, some w3, some w823, some w120, some w431, some w19703, none, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w310,
  none, none, none, none, none, none, none, none, none, none, some w916, some w19445,
  some w1011, none, some w15667, some w705, none, none, none, none, none, none, none, none,
  none, some w154, none, none, none, none, none, none, some w251, none, none, none,
  none, none, none, none, none, none, none, some w403, none, none, none, none,
  none, none, none, none, none, none, some w723, none, none, none, none, none,
  none, none, none, none, none, some w1330, none, none, none, none, none, none,
  none, none, none, none, none, some w17988, some w18050, some w2248, some w14, some w2388, some w1260, some w2446,
  some w80, some w449, none, none, some w14880, some w2247, some w15, some w2495, some w1259, some w2543, some w85, some w204,
  none, none, none, some w4564, some w2667, none, some w12950, none, none, none, none, none,
  none, none, some w18245, some w18255, some w18511, some w15240, some w1239, some w1196, none, none, none, none,
  none, some w18252, some w3984, none, some w1182, some w2128, none, none, none, none, none, none,
  some w15125, some w13048, none, none, none, none, none, none, none, none, none, some w18755,
  some w13150, none, none, none, none, none, none, none, none, none, some w18998, some w13201,
  none, none, none, none, none, none, none, none, none, some w19152, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14495,
  some w14533, none, none, none, none, some w25299, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w17955
]
private def group19_pathWords3 : PathTable 10 := ⟨#[
  0, 165232137265, 224858240545, 298089816865, 361760323105, 444690940705, 517983196705, 591183181345, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 299196965395, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 389104935220, 421233465940,
  517985411380, 0, 654816918100, 728117618260, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517985284390, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183155815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662837470840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709794883465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10295543601, 14908282401, 18699809569, 23211909921, 27289744161, 32374080289, 36949095201,
  40926266145, 45507564593, 0, 0, 14053640034, 18699809554, 23211909906, 27289744146, 32374080274,
  36949095186, 40926266130, 45507564594, 0, 0, 0, 18699810339, 24319058451, 0,
  32374088211, 0, 0, 0, 0, 0, 0, 0, 24319058484,
  26364910164, 32374088244, 36949074228, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 26327091621, 32373936741, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32374080294, 36948947238, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36949074231, 41427341927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41429373816, 44362180216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44394690441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168340513, 1519940385, 0, 0,
  0, 0, 2772661793, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209765
]⟩

private def group19_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070733863, group19_pathWords3, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group19_pathWords3.checked 19001070733863 = true from checked_of_cells (cells := group19_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, some w721, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w15556,
  none, some w15655, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w13392, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w14867, some w14879, some w209, some w14, some w11328, some w1260, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w4779, some w1259, some w1199, some w85, some w204,
  none, none, none, some w2286, some w111, some w2886, none, some w2760, some w1167, none, none, none,
  none, none, some w18243, some w168, none, some w1584, some w19000, none, none, none, none, none,
  none, some w308, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w15238,
  some w167, none, none, none, none, none, none, none, none, none, some w15350, some w161,
  none, none, none, none, none, none, none, none, none, some w15417, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17244,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w9132, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776
]
private def group19_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 436635902260,
  0, 591185518900, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591183155830, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613314609, 14053639969, 18630613537, 23211909921, 27289743921, 32374080289, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793183794, 32374080274,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18699809299, 23211909651, 27289743891,
  0, 36949094931, 40926290451, 0, 0, 0, 0, 0, 24319041844,
  27793170740, 0, 36345356596, 41429705012, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36948947239, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427341944, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44362180489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134913313, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2271584820, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246
]⟩

private def group19_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509619751, group19_pathWords4, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group19_pathWords4.checked 19138509619751 = true from checked_of_cells (cells := group19_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, none, some w358, none, some w13, none, none,
  none, some w19359, none, some w119, none, some w357, none, some w12, none, none, none, some w25,
  none, some w11678, none, some w31426, none, some w1495, none, none, none, none, some w77, some w7451,
  some w1509, some w8697, some w428, some w8752, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, some w4658,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25928, some w209, none, none, none, some w27808,
  none, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w678, none, none, none, some w10216, none, some w29519, none, none,
  none, none, none, none, none, some w1584, none, some w15419, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11041, some w9969,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, none, some w14637,
  none, some w10075, none, none, none, none, none, none, none, some w14638, none, some w25315,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group19_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 0, 581593023265, 0,
  728121033505, 0, 0, 0, 288191112610, 0, 444690940690, 0, 581593023250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444681332035, 0,
  581583414595, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444681366100,
  517918564660, 581526164020, 654820647220, 710406640180, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 709795879030, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13595211921, 18630613537, 0, 0, 0, 36349563953,
  0, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611235, 0, 0,
  0, 36345385251, 0, 44400415011, 0, 0, 0, 0, 0,
  0, 0, 36345356596, 0, 44400415028, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878090785, 1164550705, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 0, 2271584787, 0, 2775025939, 0, 0, 0, 0,
  0, 0, 0, 2271810100, 0, 2775126580, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group19_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18872490017319, group19_pathWords5, 2, [0, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords5.checked 18872490017319 = true from checked_of_cells (cells := group19_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w30095, some w740, some w30225, some w19389, some w30794, some w30848, some w19708, some w3317, some w4867, none, none,
  none, some w30224, none, some w30793, none, some w19707, some w3316, none, none, none, none, none,
  some w19388, none, some w30847, none, none, some w741, none, none, none, none, some w30479, none,
  some w72, none, some w32251, some w705, none, none, none, none, none, some w3705, none, some w31720,
  none, none, none, none, none, none, none, none, some w1004, none, none, some w8091,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w32250, none, none, none, none, none,
  none, none, none, none, none, some w32693, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26246, some w26555, some w27022, some w2254, some w4353,
  some w19010, some w11622, none, none, some w3142, some w26245, some w26554, some w27023, some w2253, some w5012, some w19009, some w11621,
  none, none, none, some w26197, some w18177, none, some w27109, none, some w2895, some w5300, none, none,
  none, none, some w26553, some w14990, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w6105, some w3984, some w28176, some w28882, some w30037, none, none, none, none, none, none,
  some w15069, none, some w28510, some w29990, none, none, none, none, none, none, none, some w2502,
  some w2024, some w15491, none, none, none, none, none, none, none, none, some w28883, some w29530,
  none, none, none, none, none, none, none, none, none, some w29531, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3381, some w25327,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17765
]
private def group19_pathWords6 : PathTable 10 := ⟨#[
  0, 166052841265, 251665864225, 298662130465, 362800636465, 457822204705, 499702719025, 591201071905, 654786863905,
  728118944305, 0, 0, 0, 298662130450, 0, 457822204690, 0, 591201071890,
  654786863890, 0, 0, 0, 0, 0, 362800636435, 0, 499702718995,
  0, 0, 728118944275, 0, 0, 0, 0, 380547240820, 0,
  517982987860, 0, 663070406740, 728117618260, 0, 0, 0, 0, 0,
  421236672325, 0, 591197714245, 0, 0, 0, 0, 0, 0,
  0, 0, 499702706470, 0, 0, 728085508390, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663070405720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 713521841545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19198812961, 23784223521, 28613887793, 31231419169, 36311573281,
  41445258017, 45505344289, 0, 0, 15729116514, 19198812946, 23784223506, 28613887794, 31231419154,
  36311573266, 41445258002, 45505344274, 0, 0, 0, 18666381843, 22675039779, 0,
  31231419939, 0, 40924176915, 45507434019, 0, 0, 0, 0, 23784203124,
  26327291988, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 26368116549, 32373936741, 36949866309, 41441900357, 45507351141, 0, 0, 0,
  0, 0, 0, 31231419174, 0, 40890741030, 45505344294, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 45505454391, 0,
  0, 0, 0, 0, 0, 0, 0, 41442047064, 44595115096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44597462409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586912340, 2787342420, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735891849
]⟩

private def group19_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100616178183, group19_pathWords6, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group19_pathWords6.checked 20100616178183 = true from checked_of_cells (cells := group19_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w8682, some w390, some w10438, some w13435, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w8681, some w205, some w9467, some w13434, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w9473, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, some w13404, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1971, some w275, some w11455,
  some w13106, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, some w17453, some w12566, some w12609, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14569, some w1140, some w612, none, none, none, none, none,
  none, none, none, some w5216, some w3647, none, none, none, none, none, none, none,
  none, none, some w3811
]
private def group19_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 457824354865, 517986402865, 591203222065, 663161750065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 457824354835, 517986402835,
  591203222035, 663161750035, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 654804922660, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 654246492775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27741758241, 31768290081, 36950201377,
  40925307681, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 2018943777,
  2270602017, 2555814689, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1967264678, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263, 2586911831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832
]⟩

private def group19_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100616307223, group19_pathWords7, 2, [0, 5, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group19_pathWords7.checked 20100616307223 = true from checked_of_cells (cells := group19_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w13435, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w13434, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w13404, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14862, some w14887, some w12795, some w14, some w15062, some w275, some w1523,
  some w15355, some w41, none, none, some w17, some w12794, some w15, none, some w289, none, none, none,
  none, none, none, some w3144, none, some w15061, some w1271, some w512, some w16, some w15426, none, none,
  none, none, some w14986, some w406, some w15100, none, some w15289, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, some w17453, none, some w12609, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w24693, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group19_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 663161750065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663161750035, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 654246492775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756437041, 15677805601, 18664039201, 23211909921, 28613886513, 31768290081, 36950065713,
  41447609377, 45507564577, 0, 0, 15729124674, 18664039186, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 18633818643, 0, 28613886483,
  32374150179, 36950065683, 40926265875, 44686459411, 0, 0, 0, 0, 23746720036,
  27256303908, 32303100196, 0, 40893034788, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 2018943777,
  0, 2555814689, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2555814692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group19_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100619977239, group19_pathWords8, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group19_pathWords8.checked 20100619977239 = true from checked_of_cells (cells := group19_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, some w7441, some w994, some w713, some w807, some w8058, some w13, none, none,
  none, some w1775, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w5333, some w426, some w6569, some w419, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w2441, none, some w1901, some w1287,
  some w80, some w449, none, none, some w183, some w121, some w2594, some w1725, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w9269, some w1522, some w1524, some w1036, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14488,
  some w1106, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11078, none, none, none, some w5782, none,
  none, none, none, none, none, none, none, none, some w24757
]
private def group19_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 361742428705, 434923674145, 517986403105, 581519514145, 654768957985,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 591129704020, 654765631060, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23263212321, 0, 31763700257, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23263212306, 27182729634, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366569044, 36945753684, 40926585140, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164612385, 1450742561, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950772, 0, 0, 0, 2557911604, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585868133
]⟩

private def group19_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19964217147943, group19_pathWords9, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group19_pathWords9.checked 19964217147943 = true from checked_of_cells (cells := group19_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w19345, some w3179, none, some w1631, some w713, some w15637, some w110, some w13, none, none,
  none, some w3178, none, none, some w712, some w15636, none, some w12, none, none, none, some w15516,
  none, none, none, none, none, none, none, none, none, none, some w19441, none,
  some w19581, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14928, some w5246, some w1025, some w15087, some w1287,
  some w80, some w449, none, none, some w18034, some w7309, some w5245, some w1043, some w15086, some w1314, some w85, some w204,
  none, none, none, some w14929, some w14987, none, some w15115, some w1217, none, none, none, none,
  none, none, some w18234, some w168, some w1791, some w18691, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23552, none, none,
  some w14601, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, some w6854, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group19_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224840346145, 298910655265, 0, 444685629985, 517986403105, 581608751905, 654820260385,
  728121033505, 0, 0, 0, 298910655250, 0, 0, 517986403090, 581608751890,
  0, 728121033490, 0, 0, 0, 298910654995, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 384523968820, 0,
  517902836020, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681915937, 24032748321, 27792851745, 31852938017, 36950065953,
  40926266145, 45507564593, 0, 0, 14052521634, 18681915954, 24032748306, 27792851730, 31852938002,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18681915939, 24032748051, 0,
  32368927251, 36345324051, 0, 0, 0, 0, 0, 0, 24032748084,
  27793170740, 31769370932, 36866498868, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1167619746, 0, 0,
  2023047954, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 2271879476, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group19_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20242316149287, group19_pathWords10, 3, [1, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group19_pathWords10.checked 20242316149287 = true from checked_of_cells (cells := group19_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w713, some w358, some w4204, some w13, none, none,
  none, some w2, none, some w119, some w712, some w357, some w4203, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w1509, none, some w428, none, none, none, none, none, none, some w66, some w5892, some w416,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w7331, some w902, some w1287,
  some w80, some w449, none, none, some w183, some w51, some w15, some w4779, some w917, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, some w7892, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w8517, some w1584, some w1524, none, none, none, none, none,
  none, some w308, some w1480, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24068, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group19_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 517986403105, 581593023265, 654825571105,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 517986403090, 581593023250,
  654825571090, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517918564660, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 581592814405, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793183793, 32369885985, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793183794, 32369885970,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32369910291, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32370204980, 36345356596, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1990542098, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group19_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21346122744359, group19_pathWords11, 3, [1, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group19_pathWords11.checked 21346122744359 = true from checked_of_cells (cells := group19_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w439, some w4833, some w3, some w10381, some w19463, some w627, some w76, some w485, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w664,
  none, none, none, none, none, none, none, none, none, none, some w2222, none,
  some w1715, none, some w1718, some w1191, none, none, none, none, none, some w1856, none, none,
  none, none, none, none, none, none, none, none, some w1714, none, some w1717, none,
  none, none, none, none, none, none, none, none, none, some w325, none, none,
  none, none, none, none, none, none, some w212, none, none, none, none, none,
  none, none, none, none, none, some w1023, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12786, some w14, some w12852, none, some w9331,
  some w80, some w2764, none, none, some w12763, some w51, some w15, some w26718, some w1619, some w3283, some w85, some w204,
  none, none, none, some w4769, some w3269, none, none, none, none, none, none, none,
  none, none, some w12831, some w12883, some w18535, some w7361, some w28932, some w29617, none, none, none, none,
  none, some w12884, some w12960, none, some w13155, some w9403, none, none, none, none, none, none,
  some w15142, none, some w19017, some w13207, none, none, none, none, none, none, none, none,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w15357, some w13205,
  none, none, none, none, none, none, none, none, none, some w15429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w7809, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17725, some w25401,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17854
]
private def group19_pathWords12 : PathTable 10 := ⟨#[
  0, 174390137905, 224789174305, 298089816865, 361691256865, 434923804705, 508219267105, 591218950945, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298091905555, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371423977780, 0,
  526538323540, 0, 663440406100, 728031786580, 0, 0, 0, 0, 0,
  445225505605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526538323030, 0, 663440405590, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 663410192680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958432905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626541601, 23211909921, 27182921761, 0, 36951184433,
  40926266145, 43827755041, 0, 0, 14049323394, 18630613554, 23211909906, 27182737794, 31763704194,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630744099, 23213998611, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23213998644,
  27826594100, 32908654164, 34917217876, 41465034324, 44965115476, 0, 0, 0, 0,
  0, 27826594629, 32908645189, 0, 41465025349, 45501986661, 0, 0, 0,
  0, 0, 0, 32908653654, 0, 41465033814, 44965114966, 0, 0,
  0, 0, 0, 0, 0, 0, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41463137064, 44934902056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934902409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2587260961, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591564084, 2810328660, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808287881
]⟩

private def group19_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609813543, group19_pathWords12, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords12.checked 22299609813543 = true from checked_of_cells (cells := group19_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w5885, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w5341, some w1658, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, none, some w1901, some w526,
  some w80, some w449, none, none, some w183, some w121, some w15, some w7863, none, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w10224, some w11489, some w1036, none, none, none, none,
  none, some w308, some w169, some w9304, some w1767, some w1110, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w250, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17531, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group19_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434925763105, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 589235385940, 654884025940, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 0, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 27182860194, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36408735316, 40930260564, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36827211621, 40930251589, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271560481, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275554900, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group19_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22438118183463, group19_pathWords13, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group19_pathWords13.checked 22438118183463 = true from checked_of_cells (cells := group19_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, none, some w299, some w1984, some w70, none, some w616, none, none,
  none, some w2, none, some w298, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w1547, none, none, none, none, some w8009, none,
  some w15584, none, some w62, some w907, none, none, none, none, none, some w8020, none, none,
  none, none, none, none, none, none, none, none, some w8032, none, none, some w7499,
  none, none, none, none, none, none, none, some w8045, none, some w1279, none, none,
  none, none, none, none, none, none, none, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w291, some w14, some w12854, some w1995, some w2541,
  some w1980, some w5048, none, none, some w4767, some w51, some w15, some w6112, some w2119, some w903, some w1997, some w3689,
  none, none, none, some w134, none, some w6904, some w2289, some w1574, some w4799, some w10351, none, none,
  none, none, some w14975, some w15015, some w27213, none, some w584, some w326, none, none, none, none,
  none, some w15029, some w9260, none, some w282, some w1851, none, none, none, none, none, none,
  some w15094, some w7898, none, some w4009, none, none, none, none, none, none, none, some w15148,
  some w18946, some w2346, none, none, none, none, none, none, none, none, none, some w13182,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9996, some w6401, none, some w10085, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17496, none, some w25135, none, none, none, none, none, none,
  none, none, none, some w11181
]
private def group19_pathWords14 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 0, 444617827105, 508225533985, 581519909665, 0,
  727013884705, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727013884435, 0, 0, 0, 0, 371382631060, 0,
  508284713620, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444563958085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 515953562710, 0, 0, 700391381110, 0, 0, 0,
  0, 0, 0, 0, 558675608935, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630611505, 23211909921, 27189196833, 31764087585, 36344992305,
  39819117345, 45438367777, 0, 0, 15724799874, 18630613554, 23211909906, 27788614194, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 0, 27788612115,
  31764087315, 36344992275, 39819117075, 45438367779, 0, 0, 0, 0, 23211479700,
  27248376468, 31767859860, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27786291525, 32247097669, 0, 41390606181, 45400426341, 0, 0, 0,
  0, 0, 0, 32263803990, 34917225558, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 35184526695, 41390605671, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43798255224,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985255457,
  2236195617, 0, 2839905057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2200520039, 0, 2737390951,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735903832
]⟩

private def group19_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904289464839, group19_pathWords14, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group19_pathWords14.checked 17904289464839 = true from checked_of_cells (cells := group19_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w19327, none, some w3, none, some w84, none, some w19688, none, none, none, none,
  some w8662, some w2, none, some w83, none, some w15647, none, some w9508, none, none, none, some w1952,
  none, none, none, none, none, some w15778, none, none, none, none, some w30370, none,
  some w401, some w9456, none, some w2570, none, none, none, none, none, some w30491, none, some w5620,
  none, none, none, none, none, none, none, none, none, some w905, none, none,
  none, none, none, none, none, none, none, some w5083, none, none, none, none,
  none, none, none, none, none, none, some w5357, some w32520, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, some w25763, some w12777, some w369, some w202, some w2442, none, none,
  some w28743, none, none, none, some w26092, some w377, some w203, some w2494, none, some w28007, some w13104, some w11627,
  none, none, none, some w26163, some w6100, none, none, some w28006, some w18883, some w13260, none, none,
  none, none, some w26438, some w26603, some w15138, some w1109, some w3544, some w7433, none, none, none, none,
  none, some w26607, some w18499, some w1692, some w9354, some w30029, none, none, none, none, none, none,
  none, some w18733, some w4611, none, none, none, none, none, none, none, none, some w15224,
  some w7955, none, none, none, none, none, none, none, none, none, some w15326, some w8603,
  none, none, none, none, none, none, none, none, none, some w29209, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3375, none, none,
  none, some w24425, none, some w25645, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24423, none, some w25640,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17774
]
private def group19_pathWords15 : PathTable 10 := ⟨#[
  0, 153168069985, 0, 298089816865, 0, 434991899425, 0, 591147779425, 0,
  0, 0, 0, 251665864210, 298089816850, 0, 434991899410, 0, 591146669170,
  0, 728118944050, 0, 0, 0, 297982724515, 0, 0, 0,
  0, 0, 728118944035, 0, 0, 0, 0, 369673017460, 0,
  517983049300, 582407558740, 0, 728116696660, 0, 0, 0, 0, 0,
  417210140485, 0, 591147394885, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591146415190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 700639954840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572926817, 15729116513, 18630681377, 22675039009, 27187061537, 0, 0,
  41391965537, 0, 0, 0, 15727875602, 18630681362, 22675038994, 27187061522, 0,
  36897644850, 40924176690, 45507434002, 0, 0, 0, 18623920547, 23104817571, 0,
  0, 36897644835, 40924176675, 45507434003, 0, 0, 0, 0, 23106066548,
  26075633780, 32651744852, 36946712148, 40921929300, 45507286612, 0, 0, 0, 0,
  0, 26099681093, 32373940581, 36946650949, 41391580997, 45507293541, 0, 0, 0,
  0, 0, 0, 0, 36946736214, 41390601302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946666823, 41391580487, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855288, 43789997176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789997177, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 0, 0,
  0, 2306102802, 0, 2842973714, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305955412, 0, 2842826324, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736149624
]⟩

private def group19_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739170823, group19_pathWords15, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group19_pathWords15.checked 17918739170823 = true from checked_of_cells (cells := group19_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w19542, some w807, some w110, some w13, none, none,
  none, some w2, none, none, some w7454, none, some w8074, some w12, none, none, none, some w25,
  none, none, none, none, some w19782, none, none, none, none, none, some w77, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w19744, some w15762, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w32383, none, none, none, none, none, none,
  none, none, none, none, none, some w18013, none, some w116, some w14, some w18273, some w1901, some w526,
  some w80, some w449, none, none, some w183, some w121, some w15, some w15005, some w27201, some w1573, some w85, some w13187,
  none, none, none, some w158, some w111, none, none, none, none, some w19048, none, none,
  none, none, some w264, some w168, none, none, some w6143, some w1009, none, none, none, none,
  none, some w308, some w169, none, some w1057, some w7986, none, none, none, none, none, none,
  some w336, some w174, some w18845, some w15475, none, none, none, none, none, none, none, some w385,
  some w167, some w19274, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3130, none, some w2163, some w12667, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17640, some w2588, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group19_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508218747265, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508219267090, 0,
  662303045650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 661987484995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653147719015, 728016045415, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696195109945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11329169281, 0, 18630611745, 23211909921, 27182410113, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 27182929938, 31763699730,
  36344969634, 40926266130, 43827755026, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 43512194371, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41391589221, 45418121061, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40821732438, 45501002838, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 45501072743, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985231393,
  0, 2557891633, 2739234689, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551399783, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group19_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040073765415, group19_pathWords16, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group19_pathWords16.checked 18040073765415 = true from checked_of_cells (cells := group19_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w883, some w7437, some w30244, some w30478, some w30664, some w2361, none, some w32228, some w208, none, none,
  none, none, some w30477, none, some w2360, none, some w32227, some w207, none, none, none, some w1219,
  none, some w1350, none, none, some w541, none, none, none, none, none, some w30475, none,
  some w265, none, some w2365, none, none, none, none, none, none, some w10393, none, some w1059,
  some w4860, none, none, none, none, none, none, none, some w2769, none, none, none,
  none, none, none, none, none, none, none, some w798, some w31868, none, none, none,
  none, none, none, none, none, none, some w1828, none, none, none, none, none,
  none, none, none, none, none, some w4862, none, none, none, none, none, none,
  none, none, none, none, none, some w25888, some w18042, some w18163, some w14964, some w10149, some w27108, some w2983,
  some w1646, some w29477, none, none, some w25980, some w18162, some w26552, none, some w4585, some w2982, some w1621, some w29476,
  none, none, none, some w9212, some w1120, some w5810, some w6912, some w957, some w2079, none, none, none,
  none, none, some w26548, some w26620, some w1374, some w1143, some w13122, some w9365, none, none, none, none,
  none, some w14992, some w11379, some w18717, some w7948, none, none, none, none, none, none, none,
  some w18477, none, some w18865, none, none, none, none, none, none, none, none, some w7924,
  some w7400, none, none, none, none, none, none, none, none, none, some w28678, some w28995,
  none, none, none, none, none, none, none, none, none, some w29073, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w23970, none, some w7810, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24768
]
private def group19_pathWords17 : PathTable 10 := ⟨#[
  0, 182946387505, 233880197665, 306646196785, 380545491745, 443548279345, 517984314145, 0, 662624887585,
  728118944545, 0, 0, 0, 0, 380545491730, 0, 517984314130, 0,
  662624887570, 728118944530, 0, 0, 0, 306646196755, 0, 443548279315, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 380542989940, 0,
  517981943380, 0, 661982181460, 0, 0, 0, 0, 0, 0,
  425514862405, 0, 591129700165, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 499702702390, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 654281091655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982180440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110237065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11349284401, 14621690401, 20023960353, 22675038769, 27721767457, 31231418929, 36947976993,
  40924177185, 44149596961, 0, 0, 14617512354, 20023960338, 23784093234, 0, 32374019634,
  36947976978, 40924177170, 44149596946, 0, 0, 0, 19165387299, 22675038739, 27788616211,
  31231418899, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23783945844,
  26594678868, 32373880404, 36945606228, 41376184404, 43506890836, 0, 0, 0, 0,
  0, 26619774789, 32373871461, 36945749829, 41373886277, 0, 0, 0, 0,
  0, 0, 0, 32300998966, 0, 40890933558, 0, 0, 0,
  0, 0, 0, 0, 0, 36945749319, 41373885767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376183384, 43506889816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43543643529, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1951963681,
  0, 2588238625, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586010951
]⟩

private def group19_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313909654023, group19_pathWords17, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group19_pathWords17.checked 18313909654023 = true from checked_of_cells (cells := group19_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, some w2180, none, some w2228, some w13, none, none,
  none, some w2, some w591, none, some w2179, none, some w2227, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w15664, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18014, some w14886, some w1318, some w14, some w1142, some w7883, some w290,
  some w80, some w3296, none, none, some w183, some w51, some w15, some w1128, some w5542, some w292, some w85, some w3295,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w18852, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3133
]
private def group19_pathWords18 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 508226536225, 0, 662589375265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 508226536210, 0,
  662589375250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653659882855, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11347064881, 15156464161, 18630588961, 23211909921, 27793179425, 31764158513, 36344996641,
  40926266145, 44114084641, 0, 0, 14049315234, 18630613554, 23211909906, 27793179410, 31764158514,
  36344996626, 40926266130, 44114084626, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40853742678, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391572
]⟩

private def group19_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588762128935, group19_pathWords18, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group19_pathWords18.checked 18588762128935 = true from checked_of_cells (cells := group19_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w13265, none, some w3, none, some w976, none, some w1134, none, none, none, none,
  some w10374, some w2, none, some w975, none, some w1133, none, some w32616, none, none, none, some w19362,
  none, some w30585, none, none, none, some w13483, none, none, none, none, some w30438, none,
  none, some w31221, some w598, some w3329, none, none, none, none, none, some w30754, none, none,
  none, none, none, none, none, none, none, none, some w31204, none, none, some w32731,
  none, none, none, none, none, none, none, some w31222, none, some w8746, none, none,
  none, none, none, none, none, none, some w31793, some w32729, none, none, none, none,
  none, none, none, none, none, some w6585, none, none, none, none, none, none,
  none, none, none, none, none, some w25757, some w12775, some w116, some w4331, some w10143, some w320, some w1323,
  some w4171, some w15432, none, none, some w26026, some w121, some w4566, some w26745, some w328, some w1333, some w4363, some w15431,
  none, none, none, some w14913, some w26421, some w26746, some w18435, none, some w18822, some w10350, none, none,
  none, none, some w26476, some w26933, none, some w18540, some w6143, some w1009, none, none, none, none,
  none, some w26834, some w27473, some w27507, some w1057, some w29614, none, none, none, none, none, none,
  some w27278, some w27508, none, some w29616, none, none, none, none, none, none, none, some w27506,
  none, some w19084, none, none, none, none, none, none, none, none, some w28350, some w29607,
  none, none, none, none, none, none, none, none, none, some w13172, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3129, none, none,
  none, some w24301, none, some w25397, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24200, none, some w7284,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25224
]
private def group19_pathWords19 : PathTable 10 := ⟨#[
  0, 153163753345, 0, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  0, 0, 0, 251596797970, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 702568364050, 0, 0, 0, 298091905315, 0, 435027411235, 0,
  0, 0, 727013884195, 0, 0, 0, 0, 371417290900, 0,
  0, 554648106580, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  445118515525, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 524826481750, 0, 0, 719426131030, 0, 0, 0,
  0, 0, 0, 0, 554649077095, 0, 700642313575, 0, 0,
  0, 0, 0, 0, 0, 0, 637106008600, 718958834200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700642190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9550784385, 15724799873, 18630611745, 22708462369, 27189082673, 31764095777, 36344992545,
  39819125537, 44934927137, 0, 0, 15373596690, 18630611730, 22708462354, 27189213202, 31764095762,
  36344992530, 39819125522, 44934927122, 0, 0, 0, 18630744083, 22710550819, 27189213203,
  31764087075, 0, 39819116835, 45438367763, 0, 0, 0, 0, 23211352980,
  27819907220, 0, 34665559636, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 27784264005, 32801655109, 34665506661, 41391589221, 44964133189, 0, 0, 0,
  0, 0, 0, 32231363670, 34665567318, 0, 44964222038, 0, 0,
  0, 0, 0, 0, 0, 34665481575, 0, 43780752743, 0,
  0, 0, 0, 0, 0, 0, 0, 39819125528, 44934927128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43780629833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 0, 0,
  0, 2271562034, 0, 2808432946, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2168092244, 0, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2744407672
]⟩

private def group19_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22302828806663, group19_pathWords19, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group19_pathWords19.checked 22302828806663 = true from checked_of_cells (cells := group19_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w19461, none, some w76, none, some w13, none, none,
  none, none, none, some w19460, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, some w19663, none, some w1495, none, none, none, none, some w77, none,
  none, some w8700, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w19659, some w525, some w19909,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w1282, none, some w3980, some w9331,
  some w80, some w449, none, none, some w1898, some w683, some w18172, none, some w5539, some w3283, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, some w18789, none, none, none,
  none, none, some w2593, some w168, none, some w11429, some w11460, some w1588, none, none, none, none,
  none, some w3393, some w169, some w18647, some w1767, some w19182, none, none, none, none, none, none,
  some w3400, some w1674, some w2505, some w19183, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w19178, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group19_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434918553745, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 434917443490, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  588723479875, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 588732069460, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582657127510, 654884025430, 719559210070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909681, 0, 31763671697, 36951184433,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 22600583074, 0, 31763667362,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 38967665987, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 36795217492, 38976255572, 43513312852, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36416070469, 40930251589, 44972450629, 0, 0, 0,
  0, 0, 0, 32364442710, 36408734806, 40930260054, 44972454998, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934902297, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group19_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162434966055, group19_pathWords20, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group19_pathWords20.checked 22162434966055 = true from checked_of_cells (cells := group19_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group19_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, some w19417, some w602, some w15583, some w70, some w15660, some w11, none, none,
  none, some w516, none, some w601, some w15582, some w69, some w15659, none, none, none, none, none,
  some w19416, some w63, some w30950, some w945, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w19729, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w15010, some w4347, some w9292,
  some w353, some w41, none, none, some w17, some w399, some w15, some w15009, some w4346, some w903, some w363, none,
  none, none, none, none, some w280, some w2887, some w424, some w10217, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w720, some w21, none, some w18819, some w1168, none, none, none, none, none, none,
  some w763, some w23, some w756, some w918, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10010, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group19_pathWords21 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 371391545905, 444684673825, 508225430305, 581519909665, 637105906465,
  728121033265, 0, 0, 0, 315804197650, 0, 444684673810, 508225430290, 581519909650,
  637105906450, 0, 0, 0, 0, 0, 371391545875, 444690940435, 508325085715,
  581526176275, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 636212643685, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27189093153, 32367813409, 36345386017,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27189093138, 32367813394,
  36344994354, 40926290706, 0, 0, 0, 0, 0, 23211885075, 27793900051,
  32374080019, 36345386019, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 39765837669, 43793352549, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023380001,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group19_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27799311106583, group19_pathWords21, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group19_pathWords21.checked 27799311106583 = true from checked_of_cells (cells := group19_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch99 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group19_seed0, group19_seed1, group19_seed2, group19_seed3, group19_seed4, group19_seed5, group19_seed6, group19_seed7, group19_seed8, group19_seed9, group19_seed10, group19_seed11, group19_seed12, group19_seed13, group19_seed14, group19_seed15, group19_seed16, group19_seed17, group19_seed18, group19_seed19, group19_seed20, group19_seed21]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192

abbrev TriangleEightLiftSeed := CliqueBoxSeed 11 3 9 8 (by decide)

structure TriangleEightLift where
  core : Nat
  paths : PathTable 10
  labels : Profile 10
  mode : Nat
  kind : Nat
  selected : Profile 10
  tags : Array Nat

private def TriangleEightLift.tag (A : TriangleEightLift) (mask : Nat) : Nat :=
  (A.tags[mask/8]?.getD 0 >>> (16*(mask%8))) % 65536

private def TriangleEightLift.refined (A : TriangleEightLift) : ProfileRules 10 where
  allowed := A.paths.rules.allowed.filter (fun p => A.tag (bitWord 10 (fun i => p.contains i)) == 0)
  blocked := A.paths.rules.blocked

private def TriangleEightLift.checkTag (A : TriangleEightLift) (seeds : Nat → Option TriangleEightLiftSeed)
    (mask : Nat) : Bool :=
  let t := A.tag mask
  let word := liftedCore A.core mask
  if t=0 then true
  else if t=1 then interferes A.paths mask
  else if t<4096 then recordedClique 11 4 word (t-3)
  else match seeds (t-4096) with
    | none => false
    | some s => s.covers word word

/-- Only profiles admitted by the certified core paths can occur outside the core. -/
private def TriangleEightLift.candidateMasks (A : TriangleEightLift) : List Nat :=
  A.paths.rules.allowed.map (fun profile => bitWord 10 (fun i => profile.contains i))

private def TriangleEightLift.checkedDemand (A : TriangleEightLift) : Bool :=
  if A.mode=4 then true
  else if A.mode=1 then A.labels.length==1 &&
    A.labels.all (fun i => decide (packedDegree A.core i≤8)) &&
    A.candidateMasks.all (fun marks =>
      !(A.labels.any (fun i => marks.testBit i.val)) || A.tag marks != 0)
  else if A.mode=2 then decide A.labels.Nodup &&
    decide (31 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum) &&
    A.candidateMasks.all (fun marks =>
      !(A.labels.any (fun i => marks.testBit i.val)) || decide ((marked marks).length≤1) || A.tag marks != 0)
  else
    let cert : Rejection 10 := ⟨A.core,A.paths,A.kind,A.selected⟩
    A.selected.all (fun i => decide (packedDegree A.core i≤8)) &&
      cert.budgetFor A.refined (packedEdges 10 A.core)

def TriangleEightLift.checked (A : TriangleEightLift) (seeds : Nat → Option TriangleEightLiftSeed) : Bool :=
  decide (A.core<2^45) && A.paths.checked A.core &&
    A.candidateMasks.all (A.checkTag seeds) && A.checkedDemand

private theorem fourLiftProfile_checked (A : TriangleEightLift) (seeds : Nat → Option TriangleEightLiftSeed)
    {G : Graph n} (h : MinimalDensityCounterexample G) {f : Fin 10→Fin n} (F : AttachmentFrame f)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    (noFour : ¬G.ContainsClique 4)
    (checked : A.checked seeds=true) (x : Fin n) (hx : x∈F.out) :
    A.tag (bitWord 10 (fun i => (externalProfile (G:=G) f x).contains i))=0 := by
  classical
  let marks := bitWord 10 (fun i => (externalProfile (G:=G) f x).contains i)
  have fits : marks<1024 := bitWord_lt _
  have bits (i : Fin 10) : marks.testBit i.val=true ↔ G.Adj x (f i) := by
    unfold marks
    rw [bitWord_bit]
    simpa using (externalProfile_mem f x i)
  obtain ⟨⟨⟨width,paths⟩,tags⟩,_⟩ := (Bool.and_eq_true_iff.mp checked).imp
    (fun x => (Bool.and_eq_true_iff.mp x).imp Bool.and_eq_true_iff.mp id) id
  have sound := A.paths.sound F (fun i j => (correct i j).mp) paths h.restrictions.noCycle
  have possible : marks ∈ A.candidateMasks :=
    List.mem_map.mpr ⟨externalProfile (G:=G) f x, sound.admitted x hx, rfl⟩
  have test := List.all_eq_true.mp tags marks possible
  unfold TriangleEightLift.checkTag at test
  dsimp only at test
  split at test
  · assumption
  · have impossible : False := by
      split at test
      · obtain ⟨a,atA,more⟩ := List.any_eq_true.mp test
        obtain ⟨b,atB,path⟩ := List.any_eq_true.mp more
        have near (i : Fin 10) (hi : i∈marked marks) : G.Adj x (f i) :=
          (bits i).mp (List.mem_filter.mp hi).2
        exact A.paths.no_link F (fun i j => (correct i j).mp) paths h.restrictions.noCycle
          (d:=0) (by decide) ⟨Graph.SimplePath.single G x,fun _ => hx⟩ (near b atB) (near a atA) path
      · let label : Fin 11→Fin n := Fin.lastCases x f
        have inj : Function.Injective label := injective_lastCases x F.injective
          (fun j e => F.fresh _ hx j e.symm)
        obtain ⟨E⟩ := exists_attachmentFrame label inj
        have adj := lift_preserves (of_decide_eq_true width) correct marks bits
        split at test
        · exact noFour (recordedClique_sound E test
            (fun i j link => (adj i j).mp link))
        · split at test
          · contradiction
          · rename_i s _
            have sub : packedSubset (liftedCore A.core marks) (liftedCore A.core marks) := by
              apply subset_bits.mpr
              exact fun _ e => e
            have absent : NoEarAtLengths G (fun i : Fin 3 => label (i.castLE (by decide))) 9 8 :=
              fun d a b => (by omega : False).elim
            exact s.rejects h (by decide) E sub sub adj absent test
    exact impossible.elim

theorem TriangleEightLift.excluded (A : TriangleEightLift) (seeds : Nat → Option TriangleEightLiftSeed)
    {G : Graph n} (h : MinimalDensityCounterexample G) {f : Fin 10→Fin n} (F : AttachmentFrame f)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    (noFour : ¬G.ContainsClique 4)
    (checked : A.checked seeds=true) (regular : A.mode≠4) : False := by
  classical
  have tag (x : Fin n) (hx : x∈F.out) := fourLiftProfile_checked A seeds h F correct noFour checked x hx
  have ⟨edges,degrees⟩ := packed_edge_degree_eq correct
  have test := (Bool.and_eq_true_iff.mp checked).2
  have locate (x : Fin n) (i : Fin 10) (seen : G.Adj x (f i)) :
      (bitWord 10 (fun j => (externalProfile (G:=G) f x).contains j)).testBit i.val=true := by
    rw [bitWord_bit]
    simpa using (externalProfile_mem f x i).mpr seen
  have certified := (Bool.and_eq_true_iff.mp checked).1
  have paths := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp certified).1).2
  have sound := A.paths.sound F (fun i j => (correct i j).mp) paths h.restrictions.noCycle
  have possible (x : Fin n) (hx : x∈F.out) :
      bitWord 10 (fun j => (externalProfile (G:=G) f x).contains j) ∈ A.candidateMasks :=
    List.mem_map.mpr ⟨externalProfile (G:=G) f x, sound.admitted x hx, rfl⟩
  have has (x : Fin n) (i : Fin 10) (hi : i∈A.labels) (seen : G.Adj x (f i)) :
      (A.labels.any (fun j => (bitWord 10 (fun a => (externalProfile (G:=G) f x).contains a)).testBit j.val))=true :=
    List.any_eq_true.mpr ⟨i,hi,locate x i seen⟩
  have profileOf (x : Fin n) :
      marked (bitWord 10 (fun i => (externalProfile (G:=G) f x).contains i)) =
        externalProfile (G:=G) f x := by
    unfold marked
    apply List.filter_congr
    intro i _
    rw [bitWord_bit]
    simp [externalProfile_mem]
  unfold TriangleEightLift.checkedDemand at test
  split at test
  · contradiction
  split at test
  · obtain ⟨⟨one,common⟩,forbid⟩ := Bool.and_eq_true_iff.mp test |>.imp Bool.and_eq_true_iff.mp id
    have positive : 0 < A.labels.length := by rw [eq_of_beq one]; decide
    obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp positive
    obtain ⟨x,hx,seen⟩ := exists_label_neighbour F (minimum_degree_nine h)
      (show G.degreeIn (labelList f) (f i)≤8 from
        degrees i ▸ of_decide_eq_true (List.all_eq_true.mp common i hi))
    have demand := List.all_eq_true.mp forbid _ (possible x hx)
    rw [has x i hi seen,tag x hx] at demand
    contradiction
  split at test
  · obtain ⟨⟨nd,large⟩,only⟩ := Bool.and_eq_true_iff.mp test |>.imp Bool.and_eq_true_iff.mp id
    let N (i : Fin 10) := F.out.filter (fun x => decide (G.Adj x (f i)))
    have lower (i : Fin 10) (_hi : i∈A.labels) : 9-packedDegree A.core i≤(N i).length := by
      have d := minimum_degree_nine h (f i)
      rw [F.degree_split,degrees] at d
      have point : (N i).length=G.degreeIn F.out (f i) := by
        unfold N Graph.degreeIn
        rw [List.countP_eq_length_filter]
        congr 1
        apply List.filter_congr
        intro x _
        exact Bool.eq_iff_iff.mpr ⟨fun y => decide_eq_true (G.symmetric (of_decide_eq_true y)),
          fun y => decide_eq_true (G.symmetric (of_decide_eq_true y))⟩
      omega
    have apart (i : Fin 10) (hi : i∈A.labels) (j : Fin 10) (_hj : j∈A.labels) (ij : i≠j) :
        ∀ x∈N i, x∉N j := by
      intro x xi xj
      obtain ⟨out,first⟩ := List.mem_filter.mp xi
      have second : G.Adj x (f j) := of_decide_eq_true (List.mem_filter.mp xj).2
      have demand := List.all_eq_true.mp only _ (possible x out)
      rw [has x i hi (of_decide_eq_true first),tag x out,profileOf x] at demand
      have maxOne : (externalProfile (G:=G) f x).length≤1 := by
        simpa using demand
      have one := (externalProfile_mem f x i).mpr (of_decide_eq_true first)
      have two := (externalProfile_mem f x j).mpr second
      have ndij : ([i,j] : List (Fin 10)).Nodup := by simp [ij]
      have atLeast := ndij.length_le_of_subset (show [i,j]⊆externalProfile (G:=G) f x from by
        intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        exact hy.elim (· ▸ one) (· ▸ two))
      simp only [List.length_cons,List.length_nil] at atLeast
      omega
    have cap := length_disjoint_bubbles (of_decide_eq_true nd) N
      (fun i _ => F.nodup.filter _) (fun i _ x hx => (List.mem_filter.mp hx).1) apart
    have lo := sum_le_pointwise A.labels (fun i => 9-packedDegree A.core i)
      (fun i => (N i).length) lower
    have demand : 31 < (A.labels.map (fun i => 9-packedDegree A.core i)).sum := of_decide_eq_true large
    have size := F.size
    have nmax := h.orderUpper
    omega
  · let cert : Rejection 10 := ⟨A.core,A.paths,A.kind,A.selected⟩
    obtain ⟨cap,budget⟩ := Bool.and_eq_true_iff.mp test
    have paths := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1).2
    have original := A.paths.sound F (fun i j => (correct i j).mp) paths h.restrictions.noCycle
    have sound : ProfileSound (G:=G) F A.refined :=
      ⟨fun x hx => List.mem_filter.mpr ⟨original.admitted x hx,beq_iff_eq.mpr (tag x hx)⟩,
       original.block,original.blockMarked⟩
    exact cert.excludedUsing h F (by decide) sound (by rw [edges]; exact Nat.le_refl _)
      (fun i hi => degrees i ▸ of_decide_eq_true (List.all_eq_true.mp cap i hi)) budget

/-- Append a vertex to an eleven-label graph. -/
private def pairLiftWord (core marks : Nat) : Nat := 2^55*marks+core

private theorem lift_pair_preserves {G : Graph n}
    {f : Fin 11→Fin n} {x : Fin n} {core : Nat} (bound : core < 2^55)
    (oldEdges : ∀ i j, packedGraph core i j=true ↔ G.Adj (f i) (f j))
    (marks : Nat) (bits : ∀ i : Fin 11, marks.testBit i.val=true ↔ G.Adj x (f i)) :
    ∀ (i j : Fin 12), packedGraph (pairLiftWord core marks) i j=true ↔
      G.Adj (Fin.lastCases x f i) (Fin.lastCases x f j) := by
  have old (i j : Fin 11) (ne : i ≠ j) : pairBit i.castSucc j.castSucc < 55 := by
    exact (show ∀ a b : Fin 11, a ≠ b → pairBit a.castSucc b.castSucc < 55 by decide) i j ne
  have entry (i : Fin 11) : pairBit i.castSucc (Fin.last 11) = 55+i.val := by
    exact (show ∀ i : Fin 11, pairBit i.castSucc (Fin.last 11) = 55+i.val by decide) i
  have distinct (i : Fin 11) : Fin.last 11 ≠ i.castSucc :=
    fun e => by have t := congrArg Fin.val e; change 11=i.val at t; have := i.isLt; omega
  have last (i : Fin 11) : packedGraph (pairLiftWord core marks) (Fin.last 11) i.castSucc=true ↔ G.Adj x (f i) := by
    rw [packedGraph_flip,packedGraph,decide_eq_true (Ne.symm (distinct i)),Bool.true_and,entry,pairLiftWord,
      Nat.testBit_two_pow_mul_add _ bound]
    simpa only [show ¬55+i.val<55 by omega,ite_false,show 55+i.val-55=i.val by omega] using bits i
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
  · simp [packedGraph,G.loopless]
  · exact last _
  · rw [← packedGraph_flip]
    exact (last _).trans ⟨G.symmetric,G.symmetric⟩
  · rename_i i j
    by_cases eq : i=j
    · subst j
      simp [packedGraph,G.loopless]
    · have neCast : i.castSucc ≠ j.castSucc := fun e => eq (Fin.castSucc_inj.mp e)
      have oldBit : pairBit i.castSucc j.castSucc = pairBit i j := rfl
      have both := oldEdges i j
      simp only [packedGraph,decide_eq_true eq,Bool.true_and] at both
      simpa only [packedGraph,decide_eq_true neCast,Bool.true_and,pairLiftWord,
        Nat.testBit_two_pow_mul_add _ bound,oldBit,show pairBit i j < 55 from old i j eq,ite_true] using both

private def pairCore (base first second : Nat) : Nat :=
  pairLiftWord (liftedCore base first) (1024+second)

inductive TrianglePairRejection where
  | clique (labels : Nat)
  | cycle (labels : List Nat)
  | budget (witness : CliqueBoxSeed 12 3 9 8 (by decide))

structure TrianglePairCertificate where
  first : Nat
  second : Nat
  reason : TrianglePairRejection

def TrianglePairCertificate.checked (P : TrianglePairCertificate) (base : Nat) : Bool :=
  let code := pairCore base P.first P.second
  match P.reason with
  | .clique labels => recordedClique 12 4 code labels
  | .cycle labels => PentagonPairProfiles.cycleWord (packedGraph (m:=12) code) 11 labels
  | .budget cert => cert.covers code code

private theorem pairCertificate_excludes {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f) {x y : Fin n}
    (hx : x∈F.out) (hy : y∈F.out) (xy : G.Adj x y) (noFour : ¬G.ContainsClique 4)
    {core : Nat} (width : core<2^45)
    (correct : ∀ i j, packedGraph core i j=true ↔ G.Adj (f i) (f j))
    (P : TrianglePairCertificate)
    (firstMarks : P.first<1024) (secondMarks : P.second<1024)
    (first : ∀ i : Fin 10, P.first.testBit i.val=true ↔ G.Adj x (f i))
    (second : ∀ i : Fin 10, P.second.testBit i.val=true ↔ G.Adj y (f i))
    (yes : P.checked core=true) : False := by
  let g : Fin 11→Fin n := Fin.lastCases x f
  let label : Fin 12→Fin n := Fin.lastCases y g
  have gInj := injective_lastCases x F.injective (fun i e => F.fresh _ hx i e.symm)
  have inj : Function.Injective label := injective_lastCases y gInj (fun i eq => by
    induction i using Fin.lastCases with
    | cast i =>
      exact F.fresh _ hy i (by simpa only [g,Fin.lastCases_castSucc] using eq.symm)
    | last =>
      exact adj_ne xy (by simpa only [g,Fin.lastCases_last] using eq))
  obtain ⟨U⟩ := exists_attachmentFrame label inj
  have old := lift_preserves width correct P.first first
  have oldWidth : liftedCore core P.first < 2^55 := by
    change 35184372088832*P.first+core<36028797018963968
    change core < 35184372088832 at width
    omega
  have bits (i : Fin 11) : (1024+P.second).testBit i.val=true ↔ G.Adj y (g i) := by
    change (2^10*1+P.second).testBit i.val=true ↔ _
    rw [Nat.testBit_two_pow_mul_add _ secondMarks]
    induction i using Fin.lastCases with
    | last =>
      change (if 10<10 then P.second.testBit 10 else (1:Nat).testBit (10-10))=true ↔ G.Adj y x
      rw [if_neg (by decide : ¬10<10)]
      exact ⟨fun _ => G.symmetric xy,fun _ => rfl⟩
    | cast i =>
      simpa only [Fin.val_castSucc, if_pos i.isLt, g, Fin.lastCases_castSucc] using second i
  have preserved := lift_pair_preserves oldWidth old (1024+P.second) bits
  have keep (i j : Fin 12) : packedGraph (pairCore core P.first P.second) i j=true →
      G.Adj (label i) (label j) := (preserved i j).mp
  cases reason : P.reason with
  | clique labels =>
    exact noFour (recordedClique_sound U (by simpa only [TrianglePairCertificate.checked,reason] using yes) keep)
  | cycle labels =>
    have row : PentagonPairProfiles.cycleWord (packedGraph (m:=12) (pairCore core P.first P.second)) 11 labels=true :=
      by simpa only [TrianglePairCertificate.checked,reason] using yes
    exact h.restrictions.noCycle (PentagonPairProfiles.tableHasCycle_sound label inj keep
      (by decide) (PentagonPairProfiles.cycleWord_sound row))
  | budget cert =>
    have row : cert.covers (pairCore core P.first P.second) (pairCore core P.first P.second)=true :=
      by simpa only [TrianglePairCertificate.checked,reason] using yes
    have sub : packedSubset (pairCore core P.first P.second) (pairCore core P.first P.second) := by
      apply subset_bits.mpr
      exact fun _ e => e
    have absent : NoEarAtLengths G (fun i : Fin 3 => label (i.castAdd 9)) 9 8 :=
      fun d a b => (by omega : False).elim
    exact cert.rejects h (by decide) U sub sub preserved absent row

structure TrianglePairAtlas where
  base : Nat
  lowLabel : Fin 10
  pairs : List TrianglePairCertificate

private def maskOf (P : Profile m) : Nat := bitWord m (fun i => P.contains i)

def TrianglePairAtlas.checked (R : TrianglePairAtlas) (A : TriangleEightLift) : Bool :=
  (R.base==A.core) &&
  (profileCap A.refined.allowed==3) &&
  testIncident 10 (packedEdges 10 A.core) 2 0 &&
  testIncident 10 (packedEdges 10 A.core) 3 (18+(9-packedDegree A.core R.lowLabel)) &&
  A.refined.allowed.all (fun P => !P.contains R.lowLabel || decide (P.length≤2)) &&
  R.pairs.all (fun p => p.checked A.core) &&
  (A.refined.allowed.filter (fun P => P.length==3)).all (fun P =>
    (A.refined.allowed.filter (fun Q => !Q.isEmpty)).all (fun Q =>
      R.pairs.any (fun C => C.first==maskOf P && C.second==maskOf Q)))

/-- The fullest profiles force at least six zero-profile neighbours.
A second deficit comes from a core label touched by profiles of size at most two. -/
theorem TrianglePairAtlas.excluded (R : TrianglePairAtlas) (A : TriangleEightLift)
    (seeds : Nat → Option TriangleEightLiftSeed) {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10→Fin n} (F : AttachmentFrame f)
    (correct : ∀ i j, packedGraph A.core i j=true ↔ G.Adj (f i) (f j))
    (noFour : ¬G.ContainsClique 4) (good : A.checked seeds=true)
    (verified : R.checked A=true) : False := by
  classical
  obtain ⟨⟨⟨⟨⟨⟨_,cap⟩,forced⟩,budget⟩,low⟩,pairs⟩,complete⟩ :=
    (Bool.and_eq_true_iff.mp verified).imp
      (fun a => (Bool.and_eq_true_iff.mp a).imp
        (fun a => (Bool.and_eq_true_iff.mp a).imp
          (fun a => (Bool.and_eq_true_iff.mp a).imp
            (fun a => (Bool.and_eq_true_iff.mp a).imp Bool.and_eq_true_iff.mp id) id) id) id) id
  have ⟨⟨⟨width,paths⟩,_⟩,_⟩ := (Bool.and_eq_true_iff.mp good).imp
    (fun a => (Bool.and_eq_true_iff.mp a).imp Bool.and_eq_true_iff.mp id) id
  have validWidth : A.core<2^45 := of_decide_eq_true width
  let out := F.out
  let profile (x : Fin n) := externalProfile (G:=G) f x
  have marked (x : Fin n) (i : Fin 10) : (maskOf (profile x)).testBit i.val=true ↔ G.Adj x (f i) := by
    unfold maskOf
    rw [bitWord_bit]
    simpa using (externalProfile_mem f x i)
  have fit (x : Fin n) : maskOf (profile x)<1024 := bitWord_lt _
  have old := A.paths.sound F (fun i j => (correct i j).mp) paths h.restrictions.noCycle
  have admitted (x : Fin n) (hx : x∈out) : profile x∈A.refined.allowed :=
    List.mem_filter.mpr ⟨old.admitted x hx,
      beq_iff_eq.mpr (fourLiftProfile_checked A seeds h F correct noFour good x hx)⟩
  have capped (x : Fin n) (hx : x∈out) : (profile x).length≤3 := by
    have p := profileCap_ge (admitted x hx)
    rw [eq_of_beq cap] at p
    exact p
  have ⟨edges,degrees⟩ := packed_edge_degree_eq correct
  have floor := incident_floor h F (by decide)
  have cut : (out.map (fun x => (profile x).length)).sum=F.cut G := by
    unfold AttachmentFrame.cut
    congr 1
    exact List.map_congr_left (fun x _ => externalProfile_length f x)
  have room : out.length=n-10 := by
    change F.out.length=n-10
    have size := F.size
    omega
  have chosen : ∃ x∈out, (profile x).length=3 := by
    apply Classical.byContradiction
    intro no
    have low (x : Fin n) (hx : x∈out) : (profile x).length≤2 := by
      have h := capped x hx
      by_cases eq : (profile x).length=3
      · exact (no ⟨x,hx,eq⟩).elim
      · omega
    have sum := sum_map_le out (fun x => (profile x).length) 2 low
    rw [cut,room] at sum
    have necessary := of_decide_eq_true (List.all_eq_true.mp forced n (order_mem h))
    omega
  obtain ⟨x,hx,xMax⟩ := chosen
  have isolatedProfiles (y : Fin n) (hy : y∈out) (xy : G.Adj x y) : (profile y).length=0 := by
    apply Classical.byContradiction
    intro hn
    have xmem : profile x∈A.refined.allowed.filter (fun P => P.length==3) :=
      List.mem_filter.mpr ⟨admitted x hx,beq_iff_eq.mpr xMax⟩
    have ymem : profile y∈A.refined.allowed.filter (fun Q => !Q.isEmpty) :=
      List.mem_filter.mpr ⟨admitted y hy,by cases e : profile y <;> simp_all⟩
    have checked := List.all_eq_true.mp (List.all_eq_true.mp complete (profile x) xmem) (profile y) ymem
    obtain ⟨cert,certMem,found⟩ := List.any_eq_true.mp checked
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp found
    have hp : cert.first=maskOf (profile x) := eq_of_beq one
    have hq : cert.second=maskOf (profile y) := eq_of_beq two
    exact pairCertificate_excludes h F hx hy xy noFour validWidth correct cert
      (hp ▸ fit x) (hq ▸ fit y)
      (fun i => hp ▸ marked x i) (fun i => hq ▸ marked y i)
      (List.all_eq_true.mp pairs cert certMem)
  let loss (y : Fin n) := 3-(profile y).length
  let N := out.filter (fun y => decide (G.Adj x y))
  let Z := out.filter (fun y => decide (G.Adj y (f R.lowLabel)))
  have ndN := F.nodup.filter (fun y => decide (G.Adj x y))
  have ndZ := F.nodup.filter (fun y => decide (G.Adj y (f R.lowLabel)))
  have noN (y : Fin n) (hy : y∈N) : (profile y).length=0 :=
    isolatedProfiles y (List.mem_filter.mp hy).1 (of_decide_eq_true (List.mem_filter.mp hy).2)
  have nonzero {y : Fin n} (hy : y∈Z) : R.lowLabel∈profile y :=
    (externalProfile_mem f y R.lowLabel).mpr (of_decide_eq_true (List.mem_filter.mp hy).2)
  have disj (y : Fin n) (hy : y∈N) (z : Fin n) (hz : z∈Z) (e : y=z) : False := by
    have p := List.length_pos_of_mem (nonzero hz)
    rw [← e,noN y hy] at p
    omega
  have listNd : (N++Z).Nodup := List.nodup_append.mpr ⟨ndN,ndZ,disj⟩
  have listSub : N++Z⊆out := by
    intro y hy
    exact (List.mem_append.mp hy).elim (fun p => (List.mem_filter.mp p).1)
      (fun p => (List.mem_filter.mp p).1)
  have sizeN : 6≤N.length := by
    have degree := minimum_degree_nine h x
    rw [F.degree_split,← externalProfile_length,xMax] at degree
    have len : N.length=G.degreeIn F.out x := by simp [N,out,Graph.degreeIn,List.countP_eq_length_filter]
    omega
  have sizeZ : 9-packedDegree A.core R.lowLabel≤Z.length := by
    have degree := minimum_degree_nine h (f R.lowLabel)
    rw [F.degree_split,degrees] at degree
    have len : Z.length=G.degreeIn F.out (f R.lowLabel) := by
      unfold Z out Graph.degreeIn
      rw [List.countP_eq_length_filter]
      congr 1
      apply List.filter_congr
      intro y _
      exact Bool.eq_iff_iff.mpr ⟨fun e => decide_eq_true (G.symmetric (of_decide_eq_true e)),
        fun e => decide_eq_true (G.symmetric (of_decide_eq_true e))⟩
    omega
  have chargeN : 3*N.length≤(N.map loss).sum := sum_at_least (fun y hy => by
    have zero := noN y hy
    simp [loss,zero])
  have chargeZ : 1*Z.length≤(Z.map loss).sum := sum_at_least (fun y hy => by
    have hit : (profile y).contains R.lowLabel=true := by simpa using nonzero hy
    have row := List.all_eq_true.mp low (profile y) (admitted y (List.mem_filter.mp hy).1)
    rw [hit] at row
    have le : (profile y).length≤2 := of_decide_eq_true (by simpa using row)
    change 1≤3-(profile y).length
    omega)
  have total : 18+(9-packedDegree A.core R.lowLabel)≤(out.map loss).sum := by
    have smaller := sum_map_of_nodup_subset loss listNd listSub
    simp only [List.map_append,List.sum_append] at smaller
    omega
  have sum : (out.map loss).sum + F.cut G ≤ 3*out.length := by
    rw [← cut,← sum_add_pointwise]
    apply sum_bounded
    intro y hy
    have cap := capped y hy
    change 3-(profile y).length+(profile y).length≤3
    omega
  have estimate := of_decide_eq_true (List.all_eq_true.mp budget n (order_mem h))
  omega

end RamseyC11.CliqueProfiles
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension ExactPathReplay

/-- The packed data contain paths. The proof fields are recovered from a
single checked bank, and never stored in the input table. -/
structure RawPath (m : Nat) where
  word : Nat
  length : Nat
  first : Fin m
  last : Fin m
  support : Nat

def RawPath.checked (w : RawPath m) : Bool :=
  originalPathCheck (packedGraph w.support) w.length w.first w.last w.word

def RawPath.certify (w : RawPath m) (ok : w.checked = true) : WordWitness m :=
  ⟨w.word, w.length, w.first, w.last, w.support, ok⟩

def checkedLookup (bank : Array (RawPath m))
    (valid : bank.toList.all RawPath.checked = true) (index : Nat) : Option (WordWitness m) :=
  match found : bank[index]? with
  | none => none
  | some w =>
    some (w.certify (List.all_eq_true.mp valid _ (by
      have eq : bank.toList[index]? = some w := by simpa using found
      exact List.mem_of_getElem? eq)))

/-- Only occupied cells are encoded in a table. Reference IDs can be used
by any certificate of the same width. -/
def pathCells (bank : Array (RawPath m))
    (valid : bank.toList.all RawPath.checked = true)
    (refs : List (Nat × Nat)) : List (Option (WordWitness m)) :=
  ((refs.foldl (fun cells (slot, index) => cells.set! slot (checkedLookup bank valid index))
    (Array.replicate (3*m*m) none)) : Array (Option (WordWitness m))).toList

def tagBlocks (blocks : List (Nat × Nat)) : Array Nat :=
  blocks.foldl (fun tags (index, word) => tags.set! index word) (Array.replicate 128 0)

structure CompactReceipt (seeds : Nat → Option TriangleEightLiftSeed) where
  record : TriangleEightLift
  checked : record.checked seeds = true
  simple : record.mode ≠ 4

theorem compact_index_of_summary_map (P : CliqueBoxPlan q e l u)
    {index : Array (CliqueSeedSummary (q+e))}
    (same : P.seeds.map CliqueBoxSeed.summary = index) :
    checkSeedIndex P index = true := by
  rw [← same]
  apply List.all_eq_true.mpr
  intro i _
  simp only [Array.getElem?_map, decide_true]

theorem compact_receipt_excludes {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {core : Nat}
    {seeds : Nat → Option TriangleEightLiftSeed}
    {keys : List Nat} {localRows : List (CompactReceipt seeds)}
    (same : localRows.map (fun row => row.record.core) = keys)
    (kept : keys.contains core = true)
    (correct : ∀ i j, packedGraph core i j = true ↔ G.Adj (f i) (f j))
    (noFour : ¬G.ContainsClique 4) : False := by
  have key : core ∈ keys := by simpa using kept
  have member : core ∈ localRows.map (fun row => row.record.core) := same.symm ▸ key
  obtain ⟨row, _, eq⟩ := List.mem_map.mp member
  exact row.record.excluded seeds h F (by simpa only [eq] using correct)
    noFour row.checked row.simple

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension ExactPathReplay

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def liftPath0 : PathTable 11 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0, 728121033505, 767062070321, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 581519358610, 0, 728121033490, 0, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 767062070291, 0, 0, 0, 0, 371390558740, 0, 0, 0, 0, 700391650900, 765487248980, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 701172909925, 764834056037, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 764843563126, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 767091098983, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 767091299960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 765330810761, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 767062070330, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 0, 31763704097, 0, 40926266145, 45507564593, 47941379393, 0, 0, 13226113170, 18630613554, 23211909906, 27793175570, 31763544722, 36344969874, 40926266130, 45507564562, 0, 0, 0, 0, 18630611475, 23211876675, 0, 31763540387, 0, 40926265635, 45507564563, 47941379395, 0, 0, 0, 0, 23211877140, 27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0, 0, 0, 27792650565, 32373940549, 0, 0, 43774478181, 47842953061, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 43823306870, 47943193686, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 47943206247, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 47833175672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 47802836873, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2450806392, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2739234697, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def liftSeed0 : CliqueBoxSeed 11 3 9 8 (by decide) where
  report := ⟨88270840021551, liftPath0, 3, [7, 8, 9]⟩
  ears := ⟨#[]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def liftPath1 : PathTable 11 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 779126154017, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 581519358610, 0, 728121033010, 779126154002, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 779125598627, 0, 0, 0, 0, 371390558740, 0, 0, 0, 662265427540, 726438278740, 779126121236, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 778482915446, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 778481936775, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 779125597097, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 779126120762, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0, 0, 0, 48695382577, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 31763544722, 0, 40926265650, 45507564562, 48655538738, 0, 0, 0, 18630611475, 23211354531, 0, 31763564835, 0, 40926265635, 45507564563, 48695382547, 0, 0, 0, 0, 23211877140, 27793175060, 0, 0, 39243511380, 43790136916, 48695382548, 0, 0, 0, 0, 0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 48655145078, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 48655182215, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 48655121048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 48695350057, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48695349818, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736866663, 3040946567, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3043459386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def liftSeed1 : CliqueBoxSeed 11 3 9 8 (by decide) where
  report := ⟨580852051362319, liftPath1, 3, [6, 9, 10]⟩
  ears := ⟨#[]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def liftPath2 : PathTable 11 := ⟨#[0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0, 726445548865, 0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610, 662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 0, 371390558740, 0, 0, 0, 0, 726406821460, 783707419156, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 783706894661, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 728049468775, 783094589831, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 783094553144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 702351229225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 783094552634, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0, 39250781505, 0, 48981713697, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544210, 0, 40926265650, 43896951826, 48981713682, 0, 0, 0, 18630611475, 0, 0, 31763540355, 0, 40926265635, 45507564563, 48943409539, 0, 0, 0, 0, 23211877140, 27793175060, 0, 0, 39212054100, 45402846804, 48981680916, 0, 0, 0, 0, 0, 27792650565, 32373940549, 0, 0, 45400426341, 48981287237, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 45503091798, 0, 0, 0, 0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 48943408007, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 48943411864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 48943408009, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48981680442, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2199995751, 0, 2736866663, 3058963335, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 3058963000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3058963002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def liftSeed2 : CliqueBoxSeed 11 3 9 8 (by decide) where
  report := ⟨1143802011075087, liftPath2, 3, [6, 7, 9, 10]⟩
  ears := ⟨#[]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def liftPath3 : PathTable 11 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 765469353281, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 581519358610, 0, 702637560850, 0, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 767062070291, 0, 0, 0, 0, 371390558740, 0, 0, 0, 662265427540, 726689936980, 766972032596, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 767091115877, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 765487223894, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 767091098983, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 766971762296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 765330810761, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 764845389978, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 0, 0, 0, 43914847553, 47941379393, 0, 0, 15442793490, 18630611730, 23211909906, 27180702258, 31763564850, 36344959890, 40926265650, 45507564562, 0, 0, 0, 0, 18630611475, 23211354531, 0, 31763564835, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 0, 23211880980, 27793175060, 0, 0, 39495169620, 43790136916, 47833445972, 0, 0, 0, 0, 0, 27792712005, 32373940549, 0, 41391589221, 45418121061, 47842951493, 0, 0, 0, 0, 0, 0, 32366531670, 36946711638, 0, 43798500438, 47943193686, 0, 0, 0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 47935735143, 0, 0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616, 47833175672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 47802836873, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def liftSeed3 : CliqueBoxSeed 11 3 9 8 (by decide) where
  report := ⟨88271915860495, liftPath3, 3, [6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def liftPath4 : PathTable 11 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 799829091649, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610, 0, 702637560850, 801421808658, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 801421808659, 0, 0, 0, 0, 371390558740, 0, 0, 591147398740, 0, 700391650900, 801332360788, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 799712768325, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 700776387670, 799829070934, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 801332348263, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 799704110712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 799690549129, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 0, 0, 0, 43914847553, 50088863041, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544722, 36344959890, 40926265650, 45507564562, 0, 0, 0, 0, 18630611475, 0, 27180632355, 31763540387, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 0, 23211880980, 27793175060, 0, 36828182100, 41391584852, 45418116692, 49982048020, 0, 0, 0, 0, 0, 27792712005, 32373940549, 36946712421, 0, 43798524229, 49989316933, 0, 0, 0, 0, 0, 0, 32366531670, 36946711638, 0, 43914826838, 50083271766, 0, 0, 0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 49981506919, 0, 0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616, 49980659320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413234, 0, 0, 0, 2271559986, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300671572, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def liftSeed4 : CliqueBoxSeed 11 3 9 8 (by decide) where
  report := ⟨18032301679100431, liftPath4, 3, [1, 3, 7]⟩
  ears := ⟨#[]⟩
  edges := 16
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

def compactLiftBankSeeds : Array (CliqueBoxSeed 11 3 9 8 (by decide)) := #[liftSeed0, liftSeed1, liftSeed2, liftSeed3, liftSeed4]

def compactLiftSeed (index : Nat) : Option TriangleEightLiftSeed := compactLiftBankSeeds[index]?


end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension ExactPathReplay

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def outerPath0 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 581519358610, 0, 728121033010, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 517983048805, 0, 0, 700391650885, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9573004865, 0, 18916942625, 23211909921, 0, 0, 0, 0, 43798525505, 0, 0, 0, 18916942610, 23211909906, 0, 0, 0, 0, 45507564562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23211877140, 0, 0, 0, 0, 43798525524, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43798525509, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 696739137, 0, 1164413217, 1416071457, 0, 0, 0, 0, 2844222785, 0, 0, 0, 1182308914, 1450744370, 0, 0, 0, 0, 2844222482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1450742292, 0, 0, 0, 0, 2737407844, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837648485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095852047, outerPath0, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[]⟩
  edges := 27
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath1 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517094849170, 581519358610, 0, 728121033010, 0, 0, 0, 0, 0, 0, 517094844835, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 662265157255, 726438008455, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15729054738, 0, 0, 0, 31763544722, 36058512018, 0, 45507564562, 0, 0, 0, 0, 0, 0, 31763540387, 36058507683, 0, 45507564563, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45402375528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 826632338, 0, 0, 0, 1988731666, 2271559986, 0, 2844152850, 0, 0, 0, 0, 0, 0, 2019901731, 2271559971, 0, 2844152851, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736866664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162952719, outerPath1, 2, [1, 2, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 22
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath2 : PathTable 10 := ⟨#[0, 178365221425, 250272516385, 298089816865, 371390036545, 0, 0, 581519970865, 654820287265, 705825378865, 0, 0, 251665994770, 298089816850, 371390562610, 0, 0, 581519358610, 654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 0, 581519970835, 0, 705825378835, 0, 0, 0, 0, 371390558740, 0, 0, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 704696125285, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 27792652865, 31764156977, 36344996641, 40926267953, 44114086177, 0, 0, 13226113170, 18630613554, 23211909906, 27793178930, 31763544722, 36344996626, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211910163, 27793178915, 31764156947, 36344998179, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0, 0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 44043507830, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2271559986, 0, 2757130386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851657743, outerPath2, 3, [1, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath3 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 517849376065, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361106929810, 0, 517986402610, 581519358610, 0, 728121033010, 0, 0, 0, 0, 361089234595, 0, 517986402595, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 581608550725, 654825431365, 714987417925, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 714375113095, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36813038913, 0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32374150162, 36950065458, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 0, 32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 32365586004, 36350534420, 40926589460, 44686713620, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36350140741, 40926589253, 44686713157, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119099407, outerPath3, 3, [6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 22
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath4 : PathTable 10 := ⟨#[0, 153168078145, 217340929345, 298089816865, 0, 0, 0, 0, 628047177025, 700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 508216715410, 581519358610, 663696523570, 728121033010, 0, 0, 0, 298089878035, 0, 0, 508216645795, 581519354275, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 655571895655, 724007208295, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 723539727145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9571886401, 13581641025, 18630615841, 23211909921, 0, 0, 0, 0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180378258, 31763544722, 0, 41481032722, 45507564562, 0, 0, 0, 18630611475, 23211971091, 27180308643, 31763540387, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516, 27793175060, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0, 0, 27793760581, 32373940549, 0, 39212189541, 43774478181, 0, 0, 0, 0, 0, 0, 32383308886, 36946711638, 40973243478, 45250450518, 0, 0, 0, 0, 0, 0, 0, 37096605031, 41391572327, 45250332007, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45221232937, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2826327059, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188866063, outerPath4, 3, [2, 9]⟩
  ears := ⟨#[]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath5 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0, 728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0, 0, 0, 0, 0, 0, 283826948515, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690813220, 0, 591146608420, 0, 728121028900, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 591146599030, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9573004881, 15729108049, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441, 40926265905, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373937474, 36946663026, 0, 45507564306, 0, 0, 0, 18541414819, 0, 27131349411, 0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924, 27793174820, 32373952804, 36946929444, 40926261540, 45507563812, 0, 0, 0, 0, 0, 27793175061, 32373936709, 36946650981, 0, 0, 0, 0, 0, 0, 0, 0, 32373940566, 36946650198, 41390785142, 45507293526, 0, 0, 0, 0, 0, 0, 0, 36946662439, 41390589287, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41390785144, 43774137976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43777271689, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 663331665, 0, 1115200049, 0, 1737073441, 0, 0, 0, 0, 0, 0, 0, 1161468018, 0, 1737073426, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073444, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038807, outerPath5, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[]⟩
  edges := 37
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath6 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 0, 0, 728121033265, 0, 0, 251665978690, 298089816850, 0, 444690797890, 517983003970, 0, 0, 0, 0, 0, 0, 297982724515, 361337686435, 418023704995, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180, 517983049300, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0, 444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0, 0, 0, 517983061270, 591146599030, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146669095, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662253683320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700454283145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9573004881, 15729108049, 18630613553, 23211909921, 0, 32373941329, 36946736721, 40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937474, 36946666818, 0, 45507563826, 0, 0, 0, 18541414819, 23104817571, 27131349411, 0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924, 27793174820, 32373940564, 36946667300, 40926253860, 45507563812, 0, 0, 0, 0, 0, 27793175061, 32373936709, 36946736661, 40925999685, 45507547717, 0, 0, 0, 0, 0, 0, 32373940566, 36946724118, 41390785142, 45507298582, 0, 0, 0, 0, 0, 0, 0, 36946662439, 41390855207, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41390785144, 43778392696, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43777271689, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1450744369, 0, 0, 0, 0, 2844206161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2844205845, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039575, outerPath6, 3, [0, 4, 9]⟩
  ears := ⟨#[]⟩
  edges := 33
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath7 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 0, 0, 728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0, 0, 0, 0, 0, 0, 296661518755, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180, 517983000100, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982999590, 591146599030, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146599015, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662252562040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700436342665, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9573004881, 15729108049, 17825307185, 23211909921, 0, 32373941329, 36946736721, 40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937474, 36946663026, 0, 45507563826, 0, 0, 0, 18541414819, 21783611811, 27131349411, 0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924, 27793174820, 32373940564, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0, 0, 27793175061, 32373936709, 36946650981, 0, 45507552021, 0, 0, 0, 0, 0, 0, 32373940566, 36946662438, 41390785142, 45507293526, 0, 0, 0, 0, 0, 0, 0, 36946662439, 41390785127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41390785144, 43777271416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43777271689, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 983070241, 1115200049, 0, 0, 0, 0, 0, 2844222001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1114081699, 0, 0, 0, 0, 0, 2844221971, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736088868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040599, outerPath7, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath8 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 591151965265, 0, 728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0, 0, 728120890690, 0, 0, 0, 283826948515, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180, 517983326500, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0, 0, 0, 517982987350, 591146599030, 0, 728116777270, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10613306961, 15729108049, 18630613553, 23211909921, 0, 32373941329, 36946990113, 40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373957906, 36946663026, 40926123330, 45507563826, 0, 0, 0, 18541414819, 0, 27131349411, 0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924, 27793174820, 32373940564, 36946989348, 40926253860, 45507555620, 0, 0, 0, 0, 0, 27793175061, 32373936709, 36946997781, 40926122565, 45507555861, 0, 0, 0, 0, 0, 0, 32373940566, 36946650198, 40922009910, 45507293526, 0, 0, 0, 0, 0, 0, 0, 36946989351, 41390589287, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41396015736, 43774137976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43860961161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 983070289, 1115200049, 0, 0, 0, 0, 0, 2844222241, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413347, 0, 0, 0, 0, 0, 2844222739, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2844222244, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042647, outerPath8, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath9 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519448625, 0, 728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0, 0, 0, 0, 0, 0, 283826948515, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860, 0, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175121, 31763634737, 36344863281, 40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937474, 36344773266, 0, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635, 0, 36344768931, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924, 27793174820, 32373937444, 0, 40926253860, 45507563812, 0, 0, 0, 0, 0, 27793175061, 32373936709, 0, 0, 43774478181, 0, 0, 0, 0, 0, 0, 32373940566, 36946650198, 0, 43777169526, 0, 0, 0, 0, 0, 0, 0, 36946711911, 41390589287, 43777272199, 0, 0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789936521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0, 0, 0, 2844222753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2735904886, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844055, outerPath9, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[]⟩
  edges := 35
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath10 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361375565665, 444690801745, 517983061345, 581519448625, 0, 728121033265, 0, 0, 251665978690, 298089816850, 0, 444690797890, 517983003970, 0, 0, 0, 0, 0, 0, 283826948515, 361337686435, 0, 0, 581453490595, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980, 517983049300, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0, 444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0, 0, 0, 517983061270, 0, 0, 700436355190, 0, 0, 0, 0, 0, 0, 0, 591147585895, 0, 700454283655, 0, 0, 0, 0, 0, 0, 0, 0, 662268352120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700688983945, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9573004881, 0, 18630611505, 23211909921, 0, 31763634737, 36946724193, 40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474, 36946666818, 0, 45507563826, 0, 0, 0, 18630611475, 22592124435, 27792655635, 32365630995, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924, 27793174820, 31760558372, 36340738340, 40926253860, 45507563812, 0, 0, 0, 0, 0, 27793175061, 32373936709, 0, 40925999685, 43798525461, 0, 0, 0, 0, 0, 0, 32373940566, 36946724118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36946711911, 41391772007, 43777272199, 0, 0, 0, 0, 0, 0, 0, 0, 41391576696, 43793061496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789936521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023371044, 0, 0, 2844221732, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2737066343, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844951, outerPath10, 3, [3, 6, 9]⟩
  ears := ⟨#[]⟩
  edges := 40
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath11 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 581519448625, 0, 728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0, 0, 0, 0, 0, 0, 296913176995, 361337686435, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140, 517983003940, 581451813460, 0, 728120767060, 0, 0, 0, 0, 0, 444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15729124641, 18630611505, 23211909921, 0, 0, 0, 0, 45507564577, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611475, 22592124435, 0, 0, 0, 0, 45507564051, 0, 0, 0, 0, 23211909924, 0, 0, 0, 0, 45507547940, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45507547941, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 982664545, 1164413217, 1450742321, 0, 0, 0, 0, 2844222753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1117287955, 1450742291, 0, 0, 0, 0, 2837730835, 0, 0, 0, 0, 1444129060, 0, 0, 0, 0, 2844221732, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2844221733, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845015, outerPath11, 2, [0, 2, 3, 4, 9]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath12 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361375565665, 444690813985, 517983061345, 581519448625, 0, 728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0, 0, 728120767810, 0, 0, 0, 0, 361337686435, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 517983265060, 581450703700, 0, 728121028900, 0, 0, 0, 0, 0, 444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0, 0, 0, 517983257110, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591150719335, 0, 700454283655, 0, 0, 0, 0, 0, 0, 0, 0, 662318487160, 726458898040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 701491144585, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611505, 0, 0, 32373953569, 36344932641, 0, 45507564321, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31694889812, 36946927908, 0, 45507547940, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36813746535, 0, 45403681127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43843196536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 0, 1985194273, 2309182497, 0, 2844222769, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023371044, 2271555876, 0, 2844221732, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309169511, 0, 2740199783, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837649016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845143, outerPath12, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath13 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519358610, 0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980, 517983069460, 581474857300, 0, 700776408340, 0, 0, 0, 0, 0, 444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700420860295, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15729124626, 0, 23211909906, 0, 0, 36946658658, 0, 45507564562, 0, 0, 0, 0, 21783611811, 0, 0, 36344768931, 0, 45507564563, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36342178581, 0, 45507552021, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45402379896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 827750546, 0, 1450744370, 0, 0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 1450742291, 0, 0, 2300990483, 0, 2844221971, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309169477, 0, 2844221973, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736871032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845967, outerPath13, 2, [1, 2, 4, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath14 : PathTable 10 := ⟨#[0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 581474858305, 0, 728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 581519358610, 0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 517983265300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0, 444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0, 0, 0, 517983256870, 0, 0, 701490174070, 0, 0, 0, 0, 0, 0, 0, 591150715495, 0, 700420860295, 0, 0, 0, 0, 0, 0, 0, 0, 662318425720, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 701490161545, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32373953554, 36946658658, 0, 45507564306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43843135096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023372130, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309165671, 0, 2740195943, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837665400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095846159, outerPath14, 2, [1, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath15 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517982995810, 581519358610, 0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 517983068485, 581474857285, 0, 728120832325, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700420860295, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23211909906, 0, 31763544722, 36946658658, 0, 45507564562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32373940549, 36946731333, 0, 45507551557, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1450744370, 0, 2023371106, 2271559986, 0, 2844221746, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022846789, 2309169477, 0, 2844221765, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309169511, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837649016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095846927, outerPath15, 2, [1, 4, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath16 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581492614465, 0, 728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 581519358610, 0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140, 517983326740, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0, 444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 700420626550, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726474503800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373957921, 36344863281, 40926127425, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373937234, 36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27792659475, 32365430115, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140, 27793175060, 32365699860, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0, 0, 27793174821, 32373940549, 0, 40926126405, 45507555621, 0, 0, 0, 0, 0, 0, 32365691190, 36946711638, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36814721895, 41391572327, 45404656487, 0, 0, 0, 0, 0, 0, 0, 0, 39279736440, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43774207881, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023372370, 2271559986, 0, 2844222226, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309170535, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837526136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848079, outerPath16, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 42
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath17 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983327265, 581519448625, 0, 728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0, 0, 0, 0, 0, 0, 0, 361337686435, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690797125, 517983310405, 581451813445, 0, 728120889925, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611505, 23211909921, 0, 32365631025, 0, 0, 45507564577, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23211909924, 0, 32373956900, 0, 0, 45507555620, 0, 0, 0, 0, 0, 0, 32373936709, 0, 0, 45507547717, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43861158279, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 1450742321, 0, 2022851937, 0, 0, 2844222241, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1444129060, 0, 2023371044, 0, 0, 2844221732, 0, 0, 0, 0, 0, 0, 2023371333, 0, 0, 2737407845, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2735883623, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848983, outerPath17, 2, [0, 3, 4, 6, 9]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath18 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 371390558785, 434902833265, 0, 581519448625, 0, 728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434890119730, 0, 591146739010, 0, 728121033010, 0, 0, 0, 0, 0, 434900535715, 0, 581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0, 0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 591147571045, 0, 700417935205, 0, 0, 0, 0, 0, 0, 517983048790, 580150436950, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 27793175105, 31763634737, 0, 40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31763544722, 0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 27181811475, 31763540387, 36813760275, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36259402309, 41391757157, 43798524229, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 40920884310, 45507224662, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43779511337, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2586984824, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2737051529, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876639, outerPath18, 3, [7, 8, 9]⟩
  ears := ⟨#[]⟩
  edges := 32
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath19 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0, 728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434926880530, 0, 591149754130, 0, 728121033490, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0, 0, 0, 517983048790, 580132680790, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11147826225, 0, 18630611505, 0, 0, 0, 36812641905, 0, 45507564593, 0, 0, 0, 18630613554, 0, 0, 0, 36344969874, 0, 45507564562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36812453460, 0, 45402388052, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0, 2271560481, 0, 2844222785, 0, 0, 0, 1135183634, 0, 0, 0, 2271560466, 0, 2739234578, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2266143284, 0, 2737407764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837660024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876655, outerPath19, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath20 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519448625, 0, 728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 591146739010, 0, 0, 0, 0, 0, 283826948515, 0, 434900535715, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434186593060, 0, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9573004881, 15722632817, 18630611505, 23211909921, 0, 31763634737, 0, 40926265905, 45507564577, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 32373937474, 36344773266, 41390925122, 45507563826, 0, 0, 0, 18630611475, 22583675299, 27792655635, 0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 21869732644, 27793174820, 31760558372, 36812453460, 40926253860, 45507563812, 0, 0, 0, 0, 0, 27793175061, 32373936709, 36259402309, 0, 45507228229, 0, 0, 0, 0, 0, 0, 32373940566, 36946650198, 40920884310, 43798524246, 0, 0, 0, 0, 0, 0, 0, 36946724119, 41390589287, 43777272199, 0, 0, 0, 0, 0, 0, 0, 0, 41391772024, 45402379896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43779511337, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073444, 0, 2271548196, 0, 2844201764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309169494, 0, 2737066358, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2737066360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876695, outerPath20, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 53
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath21 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610, 0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434390009620, 0, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 591147647350, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27149375601, 32373941569, 36344863281, 0, 45507564081, 0, 0, 15729103954, 18630613554, 23211909906, 0, 32373937234, 36946671186, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792659475, 31763540387, 36260096419, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140, 27793175060, 31761998612, 36259402324, 40926257940, 45507564052, 0, 0, 0, 0, 0, 27793174821, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0, 0, 0, 0, 32373936726, 36259402326, 41391833462, 45507228246, 0, 0, 0, 0, 0, 0, 0, 36946727959, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 41391833464, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43794044809, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 983070290, 0, 0, 0, 0, 2271559986, 0, 2844202066, 0, 0, 0, 0, 0, 0, 0, 2300929811, 0, 2837800723, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2737127800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876751, outerPath21, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 37
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath22 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 581519448625, 0, 728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010, 0, 0, 0, 0, 0, 0, 0, 434900535715, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140, 0, 591146738980, 0, 700391650900, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611505, 0, 27149375601, 0, 36344863281, 0, 45507564577, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27793174820, 0, 36259402324, 0, 45507228244, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36259402326, 0, 45507228246, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43774137976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0, 2271560241, 0, 2844222753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073444, 0, 2266212644, 0, 2844201764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309165654, 0, 2844201558, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2735887992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876759, outerPath22, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath23 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 0, 728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010, 0, 0, 0, 0, 0, 0, 0, 434900535715, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860, 0, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611505, 0, 27792655665, 0, 36344932641, 0, 45507564321, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27793174820, 0, 36344932644, 0, 45507564324, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36258292566, 0, 45507224406, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45403681144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0, 2309182497, 0, 2844222769, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073444, 0, 2271555876, 0, 2740351268, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2266178646, 0, 2844201814, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2740199800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876887, outerPath23, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath24 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361375565665, 434902833265, 517983061345, 581519448625, 0, 728121033265, 0, 0, 251665671490, 298089816850, 0, 0, 517983003970, 591146739010, 0, 0, 0, 0, 0, 0, 361337686435, 434900535715, 0, 580195199395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 517983049300, 591147398740, 0, 700776388180, 0, 0, 0, 0, 0, 444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0, 0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0, 0, 0, 0, 0, 591147587095, 0, 700454283655, 0, 0, 0, 0, 0, 0, 0, 0, 662268371320, 700472181400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700689291145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23211909921, 0, 0, 36946724193, 0, 45507564577, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36259402309, 0, 45507547717, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43793080696, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1450742321, 0, 0, 2271560241, 0, 2737407841, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309165637, 0, 2844201541, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837649016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095877655, outerPath24, 2, [0, 4, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath25 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 517983327265, 581519448625, 0, 728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010, 0, 728115668290, 0, 0, 0, 0, 0, 434900535715, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 0, 580132681300, 0, 728115590740, 0, 0, 0, 0, 0, 444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0, 0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0, 0, 0, 0, 0, 591151841815, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662336446840, 726459101560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 701778499465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15722632817, 18630611505, 23211909921, 0, 32365631025, 36946990113, 40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954, 0, 40920900930, 0, 0, 0, 0, 18630611475, 22583675299, 27181811475, 0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924, 27793174820, 32365426260, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0, 0, 27793175109, 32373936709, 36259402309, 40926122565, 45507228229, 0, 0, 0, 0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0, 0, 0, 0, 0, 0, 36813759255, 41396027927, 45403693847, 0, 0, 0, 0, 0, 0, 0, 0, 39264334200, 43861156216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43779511337, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 0, 0, 2271455521, 0, 2844222241, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2266212644, 0, 2844201764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837526136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095880727, outerPath25, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 53
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath26 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610, 0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980, 0, 591147787540, 0, 700776408340, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15729124626, 0, 0, 27132598386, 0, 36946663026, 0, 45507564562, 0, 0, 0, 0, 0, 27131349411, 0, 36816966675, 0, 45406901267, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36282446166, 0, 45507293526, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45402379896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 827750546, 0, 0, 1737073426, 0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0, 1698769315, 0, 2301060371, 0, 2837931283, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309169494, 0, 2844205398, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736871032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909455, outerPath26, 2, [1, 2, 5, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath27 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 591146538610, 0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 517983049300, 580519138900, 0, 728116696660, 0, 0, 0, 0, 0, 444690800965, 0, 591147786565, 0, 700776407365, 0, 0, 0, 0, 0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15722833217, 18630611505, 23211909921, 0, 0, 0, 41391973697, 0, 0, 0, 13226113170, 17556871730, 23211909906, 0, 31763544722, 0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0, 31763540387, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211877140, 27793175060, 32365549140, 36946736660, 40921929300, 43798525460, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36282446149, 41391972677, 45507293509, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776304937, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737040197, 0, 2309169477, 0, 2844205381, 0, 0, 0, 0, 0, 0, 0, 2267652886, 0, 2844205846, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837649016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095910415, outerPath27, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 38
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath28 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 581519448625, 0, 728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0, 0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 517983049300, 580519138900, 0, 728116696660, 0, 0, 0, 0, 0, 444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146669095, 0, 700454283655, 0, 0, 0, 0, 0, 0, 0, 0, 662253683320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700454283145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611505, 23211909921, 0, 31763634737, 36946724193, 40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 36946666818, 0, 0, 0, 0, 0, 18630611475, 22592124435, 27181681059, 32365630995, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924, 27793174820, 32365549140, 36946667300, 40921929300, 45507547940, 0, 0, 0, 0, 0, 27793175109, 32373936709, 36282446181, 40925999685, 45507547717, 0, 0, 0, 0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36946724199, 41390855207, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41391773304, 43778392696, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1117287955, 1450742291, 0, 0, 0, 0, 2837730835, 0, 0, 0, 0, 1444129060, 0, 0, 0, 0, 2844221732, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736157253, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095910423, outerPath28, 3, [2, 3, 4, 9]⟩
  ears := ⟨#[]⟩
  edges := 34
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath29 : PathTable 10 := ⟨#[0, 153168078145, 251665737025, 298089816865, 0, 0, 517983069505, 591147787585, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 434886056050, 517982995810, 591146538610, 0, 728121033010, 0, 0, 0, 0, 361086028195, 434884807075, 0, 581519354275, 0, 728116909075, 0, 0, 0, 0, 371390558740, 0, 517982987860, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0, 0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0, 0, 0, 0, 0, 591146538535, 0, 700420860295, 0, 0, 0, 0, 0, 0, 0, 0, 662251594360, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700420859785, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 45507286102, 0, 0, 0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776303736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023371046, 2267223126, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 2309165671, 0, 2736018983, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095911439, outerPath29, 2, [5, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath30 : PathTable 10 := ⟨#[0, 169812911425, 0, 298089816865, 0, 0, 0, 580519159105, 0, 728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591146538610, 0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0, 444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0, 0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0, 0, 0, 0, 0, 591151841575, 0, 701778438535, 0, 0, 0, 0, 0, 0, 0, 0, 662336443000, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 701778438025, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15722833217, 18630611505, 23211909921, 0, 32365569345, 0, 40921949505, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722, 36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0, 32365430115, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211877140, 27793175060, 32365426260, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36816957765, 40926126405, 45507293509, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41396027687, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43861152376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776304937, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022839382, 2267223126, 0, 2844205366, 0, 0, 0, 0, 0, 0, 0, 2300659047, 0, 2741322023, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837526136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095913487, outerPath30, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 43
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath31 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 591152960530, 0, 728121033010, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980, 0, 0, 0, 700776408340, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305, 0, 45402776897, 0, 0, 15729124626, 18630613554, 23211909906, 27180365970, 31763544722, 36947059986, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27180308595, 31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212, 27793175060, 32373940564, 36812842260, 0, 45402776852, 0, 0, 0, 0, 0, 27793175061, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0, 0, 0, 0, 32373940566, 36300202326, 40922911830, 45507354966, 0, 0, 0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43879055657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 827750546, 0, 0, 0, 0, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0, 0, 0, 2271559971, 0, 2844222739, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736871032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095974991, outerPath31, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 37
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath32 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 591152960545, 0, 728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0, 0, 0, 0, 0, 0, 283826948515, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980, 0, 591152959780, 0, 728121021220, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9573004881, 0, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305, 41397146657, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474, 36947059986, 0, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635, 0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924, 27793174820, 31760558372, 36300202324, 41397145892, 45507563812, 0, 0, 0, 0, 0, 27793175061, 32373936709, 0, 0, 45507351109, 0, 0, 0, 0, 0, 0, 32373940566, 36300202326, 40922850390, 45507354966, 0, 0, 0, 0, 0, 0, 0, 36946711911, 41390589287, 43777272199, 0, 0, 0, 0, 0, 0, 0, 0, 41391576696, 45403673464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789936521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0, 0, 0, 2742440993, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2844209494, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095974999, outerPath32, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[]⟩
  edges := 42
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath33 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591152960530, 0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140, 0, 591152960020, 0, 728121025300, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10040678961, 15729124641, 18630289697, 23211909921, 27710268737, 32373941569, 36947060001, 0, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 32373937234, 0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27792659475, 31763540387, 36810544755, 40926265635, 45507564051, 0, 0, 0, 0, 23206728212, 27793175060, 31761998612, 36814877460, 41397146132, 45507564052, 0, 0, 0, 0, 0, 27793174821, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0, 0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0, 0, 0, 0, 0, 0, 36946650471, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 41390593656, 45404656504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43879055657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 696739137, 0, 0, 0, 1737073441, 0, 0, 0, 2844222753, 0, 0, 0, 0, 0, 1737073426, 0, 0, 0, 2742440978, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2844209750, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095975055, outerPath33, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[]⟩
  edges := 37
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath34 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 581519517985, 0, 728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434991899410, 0, 581519358610, 0, 728121033490, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 591147386725, 0, 701172909925, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11147826225, 14049315105, 18630611505, 22675039009, 27186991665, 31763704097, 0, 40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 22675038994, 27793175570, 31763544722, 36344969874, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 27186991635, 31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36812441445, 41391572837, 43774478149, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 43798525014, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1417189938, 0, 0, 2271560466, 0, 2844214034, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309169477, 0, 2737407813, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837648504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096106031, outerPath34, 3, [1, 4, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath35 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0, 728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 435815068690, 0, 581519358610, 0, 728121033490, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180, 0, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0, 0, 0, 517983048790, 591147386230, 0, 701172909910, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18648507154, 23211909906, 27238441746, 0, 0, 0, 45507494674, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23498207764, 27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0, 0, 27792650565, 0, 0, 0, 43774478181, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43774478166, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1165531698, 1468637970, 1737073426, 0, 0, 0, 2844218386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1450742292, 1702400532, 0, 0, 0, 2737407828, 0, 0, 0, 0, 0, 1737040197, 0, 0, 0, 2737407845, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096368175, outerPath35, 2, [1, 3, 4, 5, 9]⟩
  ears := ⟨#[]⟩
  edges := 26
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath36 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610, 0, 728121033010, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180, 0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 591147386230, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0, 36326947474, 0, 45507564562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27793175060, 0, 36812453460, 0, 45402388052, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36946711638, 0, 43774478166, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45402375544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1098422834, 0, 1737073426, 0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1702400532, 0, 2300671572, 0, 2737407764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736866680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096400911, outerPath36, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 26
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath37 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508217764225, 581519448625, 662268372865, 728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508217039410, 581519358610, 662255920450, 728121033010, 0, 0, 0, 298089261475, 371381774755, 0, 508217624995, 581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0, 0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690800965, 0, 0, 662268118885, 700417935205, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 27793175105, 31763634737, 0, 40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27180702258, 31763544722, 0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 27784391075, 31763634195, 36344965539, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0, 0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 41391757430, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023371074, 0, 0, 2844222786, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941023, outerPath37, 3, [1, 6, 9]⟩
  ears := ⟨#[]⟩
  edges := 33
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath38 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980, 0, 0, 662265427540, 700776408340, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 0, 0, 0, 43798525521, 0, 0, 15729124626, 18630613554, 23211909906, 27180702258, 31760882226, 36344773266, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 0, 31763564835, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 32373940564, 0, 39243511380, 43790136916, 0, 0, 0, 0, 0, 27793175061, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32373940566, 36946711638, 0, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36946711911, 41391572327, 43798500711, 0, 0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789936521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1985222802, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300777831, 0, 2837648743, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736871032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941071, outerPath38, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 35
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath39 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508217764225, 581519448625, 662268372865, 728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0, 662255920450, 0, 0, 0, 0, 298089261475, 0, 444551408035, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980, 508174115620, 581516372260, 662265427540, 728121021220, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 662268352630, 700436355190, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611505, 0, 27181427073, 31763634737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27793174820, 31760558372, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32373940566, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 1985227137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022846806, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941079, outerPath39, 2, [0, 3, 5, 6]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath40 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508217039410, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 444550424995, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140, 508185712660, 581517812500, 662269491220, 728121025300, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 662269335670, 700420626550, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373941569, 36344863281, 41391843201, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 32373937234, 0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27792659475, 31763564835, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140, 27793175060, 31761998612, 0, 40926257940, 45507564052, 0, 0, 0, 0, 0, 27793174821, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32373936726, 36946711638, 0, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36946650471, 41391572327, 45501064551, 0, 0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43780629801, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073426, 1985222802, 0, 0, 2736289362, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023371350, 0, 0, 2843816534, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2843813223, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941135, outerPath40, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[]⟩
  edges := 42
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath41 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 581519448625, 662268372865, 728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0, 662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140, 0, 0, 662255920420, 726438278740, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27181427073, 31763634737, 36344863281, 40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 0, 41390995026, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843, 31763634195, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924, 27793174820, 32373936724, 0, 39243511380, 43780629796, 0, 0, 0, 0, 0, 27793174821, 32373936709, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32373936726, 36946650198, 0, 45501064278, 0, 0, 0, 0, 0, 0, 0, 36946650471, 41390589287, 45501064551, 0, 0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43780629801, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 0, 0, 0, 2557891617, 2844222753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2451076692, 2844222756, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2737137545, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941143, outerPath41, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[]⟩
  edges := 37
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath42 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508217039410, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444548621140, 0, 581518922260, 662265427540, 728121029140, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 726442186870, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11177125761, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641, 0, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 32373953554, 0, 41395058706, 45507564306, 0, 0, 0, 18630611475, 23211354531, 27792643155, 31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 31763108372, 0, 40926261780, 45507564308, 0, 0, 0, 0, 0, 27784288821, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32231760726, 36946711638, 39247419510, 43798500438, 0, 0, 0, 0, 0, 0, 0, 34671834471, 41391572327, 45501003111, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43845648681, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073426, 1985157266, 0, 0, 2740353042, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022839126, 0, 0, 2843812694, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837525863, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941263, outerPath42, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[]⟩
  edges := 40
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath43 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508217764225, 581519448625, 662268372865, 728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0, 662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444548621140, 508209758500, 0, 662320939300, 728121028900, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 662318487670, 726458898550, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611505, 0, 27792655665, 0, 0, 40926265905, 45507564321, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27793174820, 0, 0, 40926261540, 43845648676, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39264131190, 45501064278, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43845648681, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0, 0, 2557891361, 2844222769, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073444, 0, 0, 2557891364, 2843812692, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2586911830, 2843812694, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2740199817, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941271, outerPath43, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath44 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 581519448625, 662268372865, 728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0, 662255920450, 0, 0, 0, 0, 298089261475, 361337686435, 0, 515770689955, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 517983049300, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690797125, 507218899525, 581451813445, 0, 728120767045, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146403175, 662268371335, 728017028455, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611505, 23211909921, 0, 31763634737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23111246628, 0, 31701181220, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32373936709, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 1450742321, 0, 2022851937, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1450709796, 0, 2023371044, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023371333, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097942039, outerPath44, 2, [0, 3, 4, 6]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath45 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508217039410, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 361187649955, 0, 515737266595, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 517982987860, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690800965, 507404452165, 581474857285, 662270607685, 728120832325, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 662270460295, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23211909906, 0, 31763544722, 0, 0, 45507564562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32373940549, 0, 0, 45507551557, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1410898482, 0, 1985222802, 0, 0, 2843821410, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022846789, 0, 0, 2737406277, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2843816551, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097943055, outerPath45, 2, [1, 4, 6, 9]⟩
  ears := ⟨#[]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath46 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361475827585, 0, 517983327265, 581519448625, 662268372865, 728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0, 662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 515708171860, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690797125, 507789185605, 0, 662338802245, 728120889925, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146403175, 662336446855, 728017028455, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23146889508, 0, 31736824100, 0, 41396175140, 45507555620, 0, 0, 0, 0, 0, 0, 32373936709, 0, 40926122565, 43863511621, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41390589287, 45501007207, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43861156233, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1450709796, 0, 2023371044, 0, 2557882660, 2741469476, 0, 0, 0, 0, 0, 0, 2023371333, 0, 2557882949, 2843816517, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2551334247, 2843812711, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2741469481, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097945111, outerPath46, 2, [3, 4, 6, 8, 9]⟩
  ears := ⟨#[]⟩
  edges := 30
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath47 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 508217764225, 581519448625, 662268372865, 728121033265, 0, 0, 251659773250, 298089816850, 0, 0, 0, 591146739010, 662255920450, 0, 0, 0, 0, 298089261475, 0, 434900535715, 508217624995, 556036008355, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 0, 591147398740, 662265427540, 700776019540, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0, 0, 0, 0, 0, 0, 0, 662268372760, 700472181400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15722632817, 18630611505, 23211909921, 27181427073, 31763634737, 0, 40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 0, 41390925122, 45501343042, 0, 0, 0, 18630611475, 23211354531, 27181811475, 31763634195, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924, 27793174820, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0, 0, 27793175109, 32373936709, 36259402309, 41391589221, 45507228229, 0, 0, 0, 0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0, 0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0, 0, 0, 0, 0, 0, 0, 0, 41391773304, 43793082136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43779511337, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2167555431, 0, 2735883623, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2737067640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097973783, outerPath47, 3, [6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 33
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath48 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508217039410, 591146538610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 434891073955, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 591146415700, 662265427540, 728017040980, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 580519138390, 662271693910, 728116696150, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662271579160, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700740616585, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15722833217, 18630611505, 23211909921, 0, 0, 0, 41391973697, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 31763544722, 0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 0, 31763564835, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211877140, 27793175060, 0, 36946736724, 41390601812, 45501019732, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36282446149, 41391980869, 45507293509, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43796288536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776304937, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022839382, 2267223126, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098006543, outerPath48, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 43
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath49 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 434891078290, 508217039410, 591152960530, 0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 554749359700, 662265427540, 728016057940, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726444430360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305, 0, 45402776897, 0, 0, 14870124690, 18630613554, 23211909906, 27180702258, 31763544722, 0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27180308595, 31763564835, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212, 27793175060, 0, 36810487380, 40821290580, 45400421972, 0, 0, 0, 0, 0, 27710267717, 32373940549, 36300202309, 41391589221, 45507354949, 0, 0, 0, 0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39249663000, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43879055657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022839382, 2268206166, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2742440984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098072079, outerPath49, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath50 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 434909099905, 508217764225, 591152960545, 662268372865, 728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0, 662255920450, 728017364290, 0, 0, 0, 298089261475, 0, 0, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 0, 554749359700, 662265427540, 728016057940, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 662356173910, 728117617750, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0, 0, 0, 0, 0, 0, 0, 662354346520, 726459118360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14870129025, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305, 41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 36947060034, 40822596930, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843, 31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924, 27793174820, 0, 36810487380, 40821290580, 45400421972, 0, 0, 0, 0, 0, 27793175109, 32373936709, 34671834981, 41397260869, 45507351109, 0, 0, 0, 0, 0, 0, 32373941334, 36946650198, 40922850390, 43880883286, 0, 0, 0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0, 0, 0, 0, 0, 0, 0, 0, 39264351000, 43879055896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2742441001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098072087, outerPath50, 3, [0, 8, 9]⟩
  ears := ⟨#[]⟩
  edges := 37
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath51 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 371314956850, 434991899410, 508217039410, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 434991344035, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690800965, 0, 591147386725, 0, 700776007525, 0, 0, 0, 0, 0, 0, 517983048790, 0, 662265427030, 726438278230, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 22675039009, 27186991665, 0, 0, 0, 0, 0, 0, 13226113170, 18630613554, 22675038994, 27180702258, 31763544722, 0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23207184675, 27186991635, 31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36812441445, 41391589189, 45402392389, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 39243510870, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073426, 1947769394, 0, 0, 2844213554, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022839382, 0, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2737406279, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098203151, outerPath51, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[]⟩
  edges := 43
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath52 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 443792529970, 508217039410, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180, 0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 591147386230, 0, 700776007030, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27238441746, 31475669554, 36326947474, 0, 45507564562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36946711639, 0, 43798500439, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45402375544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737073426, 1985222802, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022839382, 2300777558, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 2300777559, 0, 2837648471, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736866680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098465295, outerPath52, 2, [1, 5, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 26
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath53 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 444617435425, 0, 581519517985, 0, 728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444617276050, 508292641810, 581519358610, 0, 728121033490, 0, 0, 0, 0, 0, 444617271715, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 508292641300, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0, 0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 701172909415, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 0, 31768290081, 0, 40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 23211909906, 27256304658, 31768290066, 36344969874, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 0, 31768256835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27256304148, 31768257300, 0, 0, 43798525524, 0, 0, 0, 0, 0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 39243241590, 43823306838, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023371794, 2271560466, 0, 2844082962, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837648472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129398319, outerPath53, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath54 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 442722982450, 0, 581519358610, 0, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442687461460, 508292641300, 591147398740, 0, 700776277780, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 662265157750, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9572996721, 13581641025, 18630611505, 23211909921, 0, 31768290081, 0, 0, 43798517361, 0, 0, 15728994066, 18630613554, 23211909906, 27253619346, 31768290066, 35809999506, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27670186275, 31763540387, 35809995171, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27256304148, 31768257300, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 41391585366, 45402388566, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 43798516759, 0, 0, 0, 0, 0, 0, 0, 0, 41391584856, 45402388056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43790067081, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1166648082, 0, 0, 0, 2271559986, 0, 2844092178, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300671572, 0, 2844092180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837648472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129431055, outerPath54, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 41
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath55 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 444617276050, 508217039410, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 444617271715, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 508292641300, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 31768290081, 0, 0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 31768290066, 0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 0, 31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27256304148, 31768257300, 0, 39243511380, 43790136916, 0, 0, 0, 0, 0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 39243241590, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1703518994, 1985518130, 0, 0, 2844082482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2022839382, 0, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902131495439, outerPath55, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[]⟩
  edges := 35
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath56 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519909650, 0, 728121033010, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0, 0, 0, 517983048790, 580126413910, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9572734577, 0, 18630611505, 0, 0, 0, 36344992305, 0, 43798255217, 0, 0, 0, 18630613554, 0, 0, 0, 36848431410, 0, 45507564562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36812453460, 0, 45402388052, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0, 2271562017, 0, 2844222785, 0, 0, 0, 1098422834, 0, 0, 0, 2303026962, 0, 2839897874, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300671572, 0, 2737407764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2737389944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243360271, outerPath56, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 22
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath57 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610, 0, 728121033010, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36345324321, 0, 0, 0, 0, 13226113170, 17572403762, 23211909906, 27792851250, 31763544722, 36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792851235, 31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 31769375252, 36345291540, 41391584852, 43798325012, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 43790076246, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43798315384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1167618354, 0, 0, 0, 2271559986, 0, 2841014578, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2271580692, 0, 2737407764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390843919, outerPath57, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 41
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath58 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 444550453810, 508217039410, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444548229460, 0, 581525189140, 662265427540, 700773201940, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 700773046390, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9572804481, 13581641025, 18630611505, 23211909921, 0, 0, 36345324321, 0, 43798325121, 0, 0, 15725918226, 18630613554, 23211909906, 27792851250, 32233593394, 36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27792851235, 31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 31769375252, 36345291540, 39243511380, 43790136916, 0, 0, 0, 0, 0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43790136921, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2271580692, 0, 2841016340, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2737394712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906392908303, outerPath58, 3, [3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 23
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath59 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0, 728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 581519358610, 0, 728121033490, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 581592883525, 0, 701172909925, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 0, 32369885985, 0, 40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 23211909906, 27793175570, 32369885970, 36349555730, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 0, 32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 0, 36349555220, 0, 43798525524, 0, 0, 0, 0, 0, 27792650565, 31837069637, 36349030725, 0, 43774478181, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 43823306870, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1452946450, 0, 0, 2271560466, 0, 2841985810, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309169477, 0, 2737407845, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685778479, outerPath59, 3, [1, 4, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath60 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361187678770, 0, 515737295410, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 515701904980, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690800965, 0, 581592883525, 0, 700774318405, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0, 0, 0, 0, 0, 13226113170, 17590295090, 23211909906, 27180702258, 32369885490, 34700958258, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22574229795, 0, 32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 32232347220, 36349555220, 39243511380, 43798394900, 0, 0, 0, 0, 0, 27792650565, 31837069637, 36349030725, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43798385688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2023117842, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910687875599, outerPath60, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath61 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 0, 0, 0, 251665994770, 298089816850, 0, 434891102770, 508217039410, 555215198770, 0, 728121033010, 0, 0, 0, 0, 0, 0, 0, 0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 554649089620, 662265427540, 700642326100, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 0, 0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27180702258, 0, 36899733810, 40926265650, 45507564562, 0, 0, 0, 18630672675, 0, 27180693923, 31763564963, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092, 27793175060, 0, 34689611348, 41390995028, 43790136916, 0, 0, 0, 0, 0, 27810537797, 32373940549, 36400472389, 41391589221, 43790145381, 0, 0, 0, 0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789866617, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164417042, 0, 0, 0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2275029524, 0, 2736289364, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2843104280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918740939279, outerPath61, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 21
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath62 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519358610, 0, 728121033010, 0, 0, 0, 279869613475, 0, 444690940195, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436529104660, 0, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 589008552310, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611475, 0, 27793183763, 0, 36345385491, 0, 44400415251, 0, 0, 0, 0, 0, 27793175060, 0, 36345360916, 0, 44400415252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36946711638, 0, 44360177782, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1168738067, 0, 1705608979, 0, 2309318419, 0, 2775025955, 0, 0, 0, 0, 0, 1737040660, 0, 2271585044, 0, 2737407764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607504399, outerPath62, 2, [2, 3, 5, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath63 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508217039410, 581519358610, 0, 728121033010, 0, 0, 0, 281444460835, 0, 444690940195, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444682287700, 508319406100, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 628043815030, 709763438710, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17590278706, 0, 27793183762, 0, 0, 0, 45507564562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27793175060, 0, 0, 0, 44400415252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43798500438, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164411186, 0, 1737073426, 0, 0, 0, 2775023922, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737040660, 0, 0, 0, 2736289364, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001609568783, outerPath63, 2, [1, 3, 5, 9]⟩
  ears := ⟨#[]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath64 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 589008692545, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 434886047890, 0, 591218950450, 0, 728121033010, 0, 0, 0, 0, 0, 434884937635, 0, 591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 582658233430, 654885131350, 719560315990, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0, 39252878657, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722, 36951184402, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077219, 0, 31763540387, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36416139589, 40930320709, 44972519749, 0, 0, 0, 0, 0, 0, 32365548630, 36409840726, 40930317398, 44972512342, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44934894377, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed64 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142354959, outerPath64, 3, [5, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 18
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath65 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508217764225, 0, 662268372865, 728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0, 662255920450, 0, 0, 0, 0, 298082994595, 0, 0, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 517982987860, 591146415700, 662255904340, 728017040980, 0, 0, 0, 0, 0, 444690797125, 0, 0, 662255919685, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 662255903830, 0, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700386207625, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17825307185, 23211909921, 27181427073, 0, 0, 40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 0, 0, 43780629826, 0, 0, 0, 18624907683, 23205087651, 27181287843, 0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924, 27793174820, 32373941844, 36946650708, 41390994980, 45501064788, 0, 0, 0, 0, 0, 27793175109, 32373936709, 36946650981, 41390993989, 43780629061, 0, 0, 0, 0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0, 0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0, 0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1115200049, 0, 0, 0, 0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2586937124, 2736289316, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2735892361, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed65 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901561137687, outerPath65, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[]⟩
  edges := 33
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath66 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361187654290, 434890119730, 517983327250, 581519358610, 0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 515708171860, 580132681300, 662265427540, 728115590740, 0, 0, 0, 0, 0, 444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726443311480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0, 0, 0, 0, 0, 14583691410, 18626549778, 23211909906, 27180702258, 31763544722, 36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27180632355, 31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 32365426260, 36343288340, 40920823380, 45507555860, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36812779845, 40926126405, 45507555653, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36812772375, 41391572327, 45402706967, 0, 0, 0, 0, 0, 0, 0, 0, 39248544120, 45402706968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43861153673, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1983551506, 2309187346, 0, 2844222226, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2166989671, 0, 2843812711, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837669656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed66 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097977871, outerPath66, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 38
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath67 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508217764225, 581519448625, 662268372865, 728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0, 662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 517982987860, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690797125, 0, 0, 662255919685, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18630611505, 23211909921, 27181427073, 31763634737, 0, 40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 0, 0, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843, 31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924, 27793174820, 32373941844, 36946650708, 41390994980, 45501064788, 0, 0, 0, 0, 0, 27793175109, 32373936709, 0, 41391589221, 43780629061, 0, 0, 0, 0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0, 0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0, 0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164089363, 0, 0, 1985227171, 0, 0, 2844221971, 0, 0, 0, 0, 0, 0, 2023371044, 0, 0, 2736289316, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2843816551, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed67 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097943063, outerPath67, 3, [2, 3, 6, 9]⟩
  ears := ⟨#[]⟩
  edges := 38
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath68 : PathTable 10 := ⟨#[0, 178832893825, 0, 298089816865, 371384887585, 0, 508224447265, 581519517985, 0, 728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0, 662303045650, 728121033490, 0, 0, 0, 298089261475, 0, 0, 508223891875, 0, 0, 726411994435, 0, 0, 0, 0, 371381672500, 0, 0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444548621125, 0, 0, 0, 726406563685, 0, 0, 0, 0, 0, 0, 515708171350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 554749347175, 662265415015, 728016045415, 0, 0, 0, 0, 0, 0, 0, 0, 0, 726406551160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 701244080425, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27188110113, 31763704097, 0, 40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954, 36344969874, 40926266130, 43827755026, 0, 0, 0, 18630611475, 23211354531, 27187554723, 31764025875, 0, 39217227075, 0, 0, 0, 0, 0, 23211876660, 27784288820, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0, 0, 27792642885, 32231760709, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32365425750, 34671834198, 41391588438, 45501002838, 0, 0, 0, 0, 0, 0, 0, 36810474855, 40821278055, 45400409447, 0, 0, 0, 0, 0, 0, 0, 0, 39211783800, 45402576504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 1450722081, 0, 0, 0, 0, 2739234689, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1450709556, 0, 0, 0, 0, 2736289364, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2843812677, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed68 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902114718247, outerPath68, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath69 : PathTable 10 := ⟨#[0, 178837218625, 0, 298089816865, 0, 0, 508224447265, 0, 0, 726445548865, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610, 662372242450, 728121033010, 0, 0, 0, 298089261475, 371384723875, 0, 508223891875, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0, 444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 662265415015, 728049468775, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 702351229225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 31764025905, 0, 39250781505, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 31764027954, 0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 23211354531, 27787340195, 31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0, 0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 41391588438, 45503091798, 0, 0, 0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164411666, 1418306322, 0, 0, 0, 2557891602, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1450717716, 0, 0, 0, 2451076692, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2586974277, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed69 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902123106831, outerPath69, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath70 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 581519358610, 0, 702637560850, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 517983049300, 591147398740, 0, 700776388180, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 0, 0, 0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544722, 36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27180632355, 31763540387, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980, 27793175060, 32366532180, 36946712148, 41391584852, 43798525460, 0, 0, 0, 0, 0, 27792712005, 32373940549, 36946712421, 0, 43914846533, 0, 0, 0, 0, 0, 0, 32366531670, 36946711638, 0, 43914826838, 0, 0, 0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0, 0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 983070226, 0, 0, 0, 0, 2271559986, 0, 2744677906, 0, 0, 0, 0, 0, 0, 0, 2271559971, 0, 2844221731, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2838632056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed70 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169619471, outerPath70, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath71 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508217039410, 581519358610, 0, 702637560850, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 517983049300, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 0, 0, 0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180702258, 31763564850, 36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0, 31763564835, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980, 27793175060, 32366532180, 36946712148, 39495169620, 43798525460, 0, 0, 0, 0, 0, 27792712005, 32373940549, 0, 41391589221, 43914846533, 0, 0, 0, 0, 0, 0, 32366531670, 36946711638, 0, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0, 0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1981323826, 2271559986, 0, 2744677906, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2309169511, 0, 2737406311, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2838632056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed71 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903171683855, outerPath71, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 35
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath72 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 361187654290, 0, 517983327250, 581519358610, 0, 702637560850, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 515708171860, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0, 444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 32365569345, 0, 0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180702258, 32366810130, 36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0, 31763564835, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980, 27793175060, 32365426260, 36343288340, 39495169620, 45507555860, 0, 0, 0, 0, 0, 27792712005, 32373940549, 36343193925, 40926126405, 45507555653, 0, 0, 0, 0, 0, 0, 32366531670, 36946711638, 0, 43798500438, 0, 0, 0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0, 0, 0, 0, 0, 0, 0, 0, 39494899320, 45402706968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1983551506, 2302039058, 0, 2844222226, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2166989671, 0, 2843812711, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2838909976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed72 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903171686927, outerPath72, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath73 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508217764225, 581519448625, 662268372865, 702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0, 662255920450, 726680429890, 0, 0, 0, 298089261475, 0, 0, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 0, 591146415700, 662265427540, 702631016020, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 662255903830, 726680413270, 0, 0, 0, 0, 0, 0, 0, 591146403175, 0, 702631003495, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763634737, 36344965425, 40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0, 0, 39485662530, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843, 31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740, 27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0, 0, 27792708165, 32373936709, 36946650981, 41390993989, 45417525829, 0, 0, 0, 0, 0, 0, 32366470230, 36946650198, 39485645910, 43914437718, 0, 0, 0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0, 0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43793082249, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164413217, 0, 0, 0, 2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2167567956, 2586937124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2468632184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed73 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903171748375, outerPath73, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[]⟩
  edges := 42
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath74 : PathTable 10 := ⟨#[0, 156069567025, 251665994785, 298089816865, 0, 0, 508218155905, 581519448625, 662372242465, 726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0, 662255920450, 726680429890, 0, 0, 0, 298089261475, 0, 0, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0, 0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0, 444690797125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591146403175, 662365685095, 728048485735, 0, 0, 0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700490077225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181818753, 31763634225, 36344965425, 39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0, 0, 39485662530, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843, 31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740, 27793174820, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0, 0, 27792708165, 32373936709, 0, 41391589221, 45418121061, 0, 0, 0, 0, 0, 0, 32366470230, 36946650198, 41397855318, 45503030358, 0, 0, 0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0, 0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43896951849, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1985227057, 2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2199012711, 2467448167, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2468632184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed74 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903180071447, outerPath74, 3, [0, 6, 7, 8]⟩
  ears := ⟨#[]⟩
  edges := 37
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath75 : PathTable 10 := ⟨#[0, 178837218625, 0, 298089816865, 0, 0, 0, 581519517985, 0, 728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444590543890, 0, 581525189650, 662372242450, 728121033490, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 726407546725, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 727259953270, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 702351229225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11147826225, 0, 18127149345, 0, 0, 0, 36345324321, 0, 45456261921, 0, 0, 0, 18630613554, 0, 0, 0, 36345324306, 0, 45456261906, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36345291540, 0, 45456261908, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 693532721, 0, 1164411681, 0, 0, 0, 2271560481, 0, 2841016369, 0, 0, 0, 1164411666, 0, 0, 0, 2271560466, 0, 2743686162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2271580692, 0, 2841016372, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2840859192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed75 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906399199791, outerPath75, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 22
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath76 : PathTable 10 := ⟨#[0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0, 726445548865, 0, 0, 251665994770, 298089816850, 0, 444590543890, 0, 581519358610, 662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 727259953270, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 702351229225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11065058625, 13581641025, 18630611745, 23211909921, 27786384705, 0, 36345324321, 39250781505, 45456261921, 0, 0, 15442793490, 18630611730, 23211909906, 27786826770, 32273683474, 36345324306, 39601984530, 45456261906, 0, 0, 0, 18630611475, 0, 27792851235, 31763540355, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980, 27793175060, 31769244180, 36345295380, 40105423380, 45456261908, 0, 0, 0, 0, 0, 27792712005, 32373940549, 0, 0, 45400426341, 0, 0, 0, 0, 0, 0, 32366531670, 36946711638, 40065185910, 45503091798, 0, 0, 0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0, 0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164411666, 0, 0, 0, 2271580946, 0, 2743686162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2271580692, 0, 2839049812, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2840859192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed76 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907472941583, outerPath76, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 45
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath77 : PathTable 10 := ⟨#[0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0, 726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 0, 565483820050, 662372242450, 702385902610, 0, 0, 0, 0, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 0, 726406821460, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 582407558230, 0, 727866020950, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 727834694200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 702351229225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9539380545, 13581641025, 18630673185, 23211909921, 0, 0, 35208521025, 39250781505, 43798455617, 0, 0, 15191135250, 18630673170, 23211909906, 27180369810, 31763544210, 36899733810, 40926265650, 43896951826, 0, 0, 0, 18630611475, 0, 27180308355, 31763540355, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212864020, 27793175060, 0, 35184539220, 39212054100, 45402846804, 0, 0, 0, 0, 0, 27808440645, 32373940549, 36400472389, 0, 45491626309, 0, 0, 0, 0, 0, 0, 32618189910, 36946711638, 40671253590, 45503091798, 0, 0, 0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 40639926840, 45489668408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43789866617, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2736019064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed77 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919284101647, outerPath77, 3, [1, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 27
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath78 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 371267770930, 434890119730, 508224447250, 581519358610, 0, 728121033010, 0, 0, 0, 0, 371384723875, 435007072675, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0, 444690800965, 0, 0, 662265169765, 700776191845, 0, 0, 0, 0, 0, 0, 517983048790, 0, 662265365590, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0, 0, 0, 0, 0, 0, 0, 662265357640, 726438208840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700641072265, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 31764025905, 0, 0, 0, 0, 0, 13277415570, 18630613554, 23211909906, 27188110098, 31764027954, 0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23204235555, 27180632355, 31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140, 27793175060, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0, 0, 27792650565, 32373940549, 36946712421, 41391585349, 43798524229, 0, 0, 0, 0, 0, 0, 32365548630, 36946711638, 39243449430, 43790074966, 0, 0, 0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0, 0, 0, 0, 0, 0, 0, 0, 39243441480, 43790067016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43779511433, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1737040197, 0, 0, 0, 2736879685, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2837648470, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed78 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112653839, outerPath78, 3, [4, 5, 9]⟩
  ears := ⟨#[]⟩
  edges := 35
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def outerPath79 : PathTable 10 := ⟨#[0, 153163753345, 0, 298089816865, 0, 435025322785, 0, 589574939425, 0, 0, 0, 0, 251596797970, 298089816850, 0, 435025322770, 0, 589574939410, 0, 702568364050, 0, 0, 0, 298091905315, 0, 435027411235, 0, 0, 0, 727013884195, 0, 0, 0, 0, 371417290900, 0, 0, 554648106580, 662265427540, 726689936980, 0, 0, 0, 0, 0, 445118515525, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524826481750, 0, 0, 719426131030, 0, 0, 0, 0, 0, 0, 0, 554649077095, 0, 700642313575, 0, 0, 0, 0, 0, 0, 0, 0, 637106008600, 718958834200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700642190665, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9550784385, 15724799873, 18630611745, 22708462369, 27189082673, 31764095777, 36344992545, 39819125537, 44934927137, 0, 0, 15373596690, 18630611730, 22708462354, 27189213202, 31764095762, 36344992530, 39819125522, 44934927122, 0, 0, 0, 18630744083, 22710550819, 27189213203, 31764087075, 0, 39819116835, 45438367763, 0, 0, 0, 0, 23211352980, 27819907220, 0, 34665559636, 39495169620, 43790136916, 0, 0, 0, 0, 0, 27784264005, 32801655109, 34665506661, 41391589221, 44964133189, 0, 0, 0, 0, 0, 0, 32231363670, 34665567318, 0, 44964222038, 0, 0, 0, 0, 0, 0, 0, 34665481575, 0, 43780752743, 0, 0, 0, 0, 0, 0, 0, 0, 39819125528, 44934927128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43780629833, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1164419858, 0, 0, 0, 2271562034, 0, 2808432946, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2168092244, 0, 2736289364, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2744407672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def outerSeed79 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22302828806663, outerPath79, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[]⟩
  edges := 33
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

def outerSeeds : Array (CliqueBoxSeed 10 3 7 8 (by decide)) := #[outerSeed0, outerSeed1, outerSeed2, outerSeed3, outerSeed4, outerSeed5, outerSeed6, outerSeed7, outerSeed8, outerSeed9, outerSeed10, outerSeed11, outerSeed12, outerSeed13, outerSeed14, outerSeed15, outerSeed16, outerSeed17, outerSeed18, outerSeed19, outerSeed20, outerSeed21, outerSeed22, outerSeed23, outerSeed24, outerSeed25, outerSeed26, outerSeed27, outerSeed28, outerSeed29, outerSeed30, outerSeed31, outerSeed32, outerSeed33, outerSeed34, outerSeed35, outerSeed36, outerSeed37, outerSeed38, outerSeed39, outerSeed40, outerSeed41, outerSeed42, outerSeed43, outerSeed44, outerSeed45, outerSeed46, outerSeed47, outerSeed48, outerSeed49, outerSeed50, outerSeed51, outerSeed52, outerSeed53, outerSeed54, outerSeed55, outerSeed56, outerSeed57, outerSeed58, outerSeed59, outerSeed60, outerSeed61, outerSeed62, outerSeed63, outerSeed64, outerSeed65, outerSeed66, outerSeed67, outerSeed68, outerSeed69, outerSeed70, outerSeed71, outerSeed72, outerSeed73, outerSeed74, outerSeed75, outerSeed76, outerSeed77, outerSeed78, outerSeed79]


end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension ExactPathReplay

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def compactRowPath0 : PathTable 10 := ⟨#[0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0, 700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217039410, 581519358610, 0, 702637560850, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 591147398740, 662265427540, 700776019540, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def compactRowData0 : TriangleEightLift :=
  ⟨17903171715599, compactRowPath0, [9], 1, 0, [], tagBlocks [(64, 5368834951725011767900533204413583364), (65, 5368834951725011767900533204413579264), (66, 5368834951725011767900533204413583361), (67, 5368834951725011767900533204413579264), (68, 5368834951725011767900533204413579264), (69, 5368834951725011767900533204413579264), (70, 5368834951725011767900533204413579264), (71, 5368834951725011767900533204413579264), (72, 5368834951725011767900533204413579264), (73, 5368834951725011767900533204413579264), (74, 5368834951725011767900533204413579264), (75, 5368834951725011767900533204413579264), (76, 5368834951725011767900533204413579264), (77, 5368834951725011767900533204413579264), (78, 5368834951725011767900533204413579264), (79, 5368834951725011767900533204413579264), (80, 5368834951725011767900533204413579264), (81, 5368834951725011767900533204413579264), (82, 5368834951725011767900533204413579264), (83, 5368834951725011767900533204413579264), (84, 5368834951725011767900533204413579264), (85, 5368834951725011767900533204413579264), (86, 5368834951725011767900533204413579264), (87, 5368834951725011767900533204413579264), (88, 6334602168887379207080452586457006080), (89, 6334602168887379207080452586457006080), (90, 6334602168887379207080452586457006080), (91, 6334602168887379207080452586457006080), (92, 6334602168887379207080452586457006080), (93, 6334602168887379207080452586457006080), (94, 6334602168887379207080452586457006080), (95, 6334602168887379207080452586457006080), (96, 9341084582143408800449000170613374976), (97, 9341084582143408800449000170613374976), (98, 9341084582143408800449000170613374976), (99, 9341084582143408800449000170613374976), (100, 9341084582143408800449000170613374976), (101, 9341084582143408800449000170613374976), (102, 9341084582143408800449000170613374976), (103, 9341084582143408800449000170613374976), (104, 9341084582143408800449000170613374976), (105, 9341084582143408800449000170613374976), (106, 9341084582143408800449000170613374976), (107, 9341084582143408800449000170613374976), (108, 9341084582143408800449000170613374976), (109, 9341084582143408800449000170613374976), (110, 9341084582143408800449000170613374976), (111, 9341084582143408800449000170613374976), (112, 9341084582143408800449000170613374976), (113, 9341084582143408800449000170613374976), (114, 9341084582143408800449000170613374976), (115, 9341084582143408800449000170613374976), (116, 9341084582143408800449000170613374976), (117, 9341084582143408800449000170613374976), (118, 9341084582143408800449000170613374976), (119, 9341084582143408800449000170613374976), (120, 9341084582143408800792399642280329216), (121, 9341084582143408800792399642280329216), (122, 9341084582143408800792399642280329216), (123, 9341084582143408800792399642280329216), (124, 9341084582143408800792399642280329216), (125, 9341084582143408800792399642280329216), (126, 9341084582143408800792399642280329216), (127, 9341084582143408800792399642280329216)]⟩
def compactReceipt0 : CompactReceipt compactLiftSeed where
  record := compactRowData0
  checked := by decide +kernel
  simple := by decide

private def compactRowPath1 : PathTable 10 := ⟨#[0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0, 726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 581519358610, 662372242450, 726796751890, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 702351229225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def compactRowData1 : TriangleEightLift :=
  ⟨17903180071439, compactRowPath1, [1], 1, 0, [], tagBlocks [(0, 5368834951725011767900550809484525568), (1, 5368834951725011767900533204413579264), (2, 5368834951725011767900550800894590976), (3, 5368834951725011767900533204413579264), (4, 5368834951725011767900550805189558272), (5, 5368834951725011767900533204413579264), (6, 5368834951725011767900533204413579264), (7, 5368834951725011767900533204413579264), (8, 5368834951725011767900533204413579264), (9, 5368834951725011767900533204413579264), (10, 5368834951725011767900533204413579264), (11, 5368834951725011767900533204413579264), (12, 5368834951725011767900533204413579264), (13, 5368834951725011767900533204413579264), (14, 5368834951725011767900533204413579264), (15, 5368834951725011767900533204413579264), (16, 6023064355900400049095375741895311360), (17, 6023064355900400049095375741895311360), (18, 6023064355900400049095375741895311360), (19, 6023064355900400049095375741895311360), (20, 6023064355900400049095375741895311360), (21, 6023064355900400049095375741895311360), (22, 6023064355900400049095375741895311360), (23, 6023064355900400049095375741895311360), (24, 6023064355900400049095375741895311360), (25, 6023064355900400049095375741895311360), (26, 6023064355900400049095375741895311360), (27, 6023064355900400049095375741895311360), (28, 6023064355900400049095375741895311360), (29, 6023064355900400049095375741895311360), (30, 6023064355900400049095375741895311360), (31, 6023064355900400049095375741895311360), (32, 6692972775752873699906967846516686848), (33, 6692972775752873699906967846516686848), (34, 6692972775752873699906967846516686848), (35, 6692972775752873699906967846516686848), (36, 6692972775752873699906967846516686848), (37, 6692972775752873699906967846516686848), (38, 6692972775752873699906967846516686848), (39, 6692972775752873699906967846516686848), (40, 6692972775752873699906967846516686848), (41, 6692972775752873699906967846516686848), (42, 6692972775752873699906967846516686848), (43, 6692972775752873699906967846516686848), (44, 6692972775752873699906967846516686848), (45, 6692972775752873699906967846516686848), (46, 6692972775752873699906967846516686848), (47, 6692972775752873699906967846516686848), (48, 7347212162676738778408347170536161280), (49, 7347212162676738778408347170536161280), (50, 7347212162676738778408347170536161280), (51, 7347212162676738778408347170536161280), (52, 7347212162676738778408347170536161280), (53, 7347212162676738778408347170536161280), (54, 7347212162676738778408347170536161280), (55, 7347212162676738778408347170536161280), (56, 7347212162676738778408347170536161280), (57, 7347212162676738778408347170536161280), (58, 7347212162676738778408347170536161280), (59, 7347212162676738778408347170536161280), (60, 7347212162676738778408347170536161280), (61, 7347212162676738778408347170536161280), (62, 7347212162676738778408347170536161280), (63, 7347212162676738778408347170536161280), (64, 5368834951725011767900533204413579264), (65, 5368834951725011767900533204413579264), (66, 5368834951725011767900533204413579264), (67, 5368834951725011767900533204413579264), (68, 5368834951725011767900533204413579264), (69, 5368834951725011767900533204413579264), (70, 5368834951725011767900533204413579264), (71, 5368834951725011767900533204413579264), (72, 5368834951725011767900533204413579264), (73, 5368834951725011767900533204413579264), (74, 5368834951725011767900533204413579264), (75, 5368834951725011767900533204413579264), (76, 5368834951725011767900533204413579264), (77, 5368834951725011767900533204413579264), (78, 5368834951725011767900533204413579264), (79, 5368834951725011767900533204413579264), (80, 6023064355900400049095375741895311360), (81, 6023064355900400049095375741895311360), (82, 6023064355900400049095375741895311360), (83, 6023064355900400049095375741895311360), (84, 6023064355900400049095375741895311360), (85, 6023064355900400049095375741895311360), (86, 6023064355900400049095375741895311360), (87, 6023064355900400049095375741895311360), (88, 6023064355900400049095375741895311360), (89, 6023064355900400049095375741895311360), (90, 6023064355900400049095375741895311360), (91, 6023064355900400049095375741895311360), (92, 6023064355900400049095375741895311360), (93, 6023064355900400049095375741895311360), (94, 6023064355900400049095375741895311360), (95, 6023064355900400049095375741895311360), (96, 9341084579968518065269693681833607168), (97, 9341084579968518065269693681833607168), (98, 9341084579968518065269693681833607168), (99, 9341084579968518065269693681833607168), (100, 9341084579968518065269693681833607168), (101, 9341084579968518065269693681833607168), (102, 9341084579968518065269693681833607168), (103, 9341084579968518065269693681833607168), (104, 9341084579968518065269693681833607168), (105, 9341084579968518065269693681833607168), (106, 9341084579968518065269693681833607168), (107, 9341084579968518065269693681833607168), (108, 9341084579968518065269693681833607168), (109, 9341084579968518065269693681833607168), (110, 9341084579968518065269693681833607168), (111, 9341084579968518065269693681833607168), (112, 9341084579968518065269693681833607168), (113, 9341084579968518065269693681833607168), (114, 9341084579968518065269693681833607168), (115, 9341084579968518065269693681833607168), (116, 9341084579968518065269693681833607168), (117, 9341084579968518065269693681833607168), (118, 9341084579968518065269693681833607168), (119, 9341084579968518065269693681833607168), (120, 9341084579968518065269693681833607168), (121, 9341084579968518065269693681833607168), (122, 9341084579968518065269693681833607168), (123, 9341084579968518065269693681833607168), (124, 9341084579968518065269693681833607168), (125, 9341084579968518065269693681833607168), (126, 9341084579968518065269693681833607168), (127, 9341084579968518065269693681833607168)]⟩
def compactReceipt1 : CompactReceipt compactLiftSeed where
  record := compactRowData1
  checked := by decide +kernel
  simple := by decide

private def compactRowPath2 : PathTable 10 := ⟨#[0, 178837218625, 0, 298089816865, 0, 0, 0, 581519909665, 0, 727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 0, 508225533970, 581519909650, 662372242450, 727013884690, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 700771829605, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 702351229225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def compactRowData2 : TriangleEightLift :=
  ⟨17905327555087, compactRowPath2, [1], 1, 0, [], tagBlocks [(0, 5368834951725011767900550809484525568), (1, 5368834951725011767900533204413579264), (2, 5368834951725011767900533204413579264), (3, 5368834951725011767900533204413579264), (4, 5368834951725011767900550805189558272), (5, 5368834951725011767900533204413579264), (6, 5368834951725011767900533204413579264), (7, 5368834951725011767900533204413579264), (8, 5368834951725011767900533204413579264), (9, 5368834951725011767900533204413579264), (10, 5368834951725011767900533204413579264), (11, 5368834951725011767900533204413579264), (12, 5368834951725011767900533204413579264), (13, 5368834951725011767900533204413579264), (14, 5368834951725011767900533204413579264), (15, 5368834951725011767900533204413579264), (16, 6023064355900400049095375741895311360), (17, 6023064355900400049095375741895311360), (18, 6023064355900400049095375741895311360), (19, 6023064355900400049095375741895311360), (20, 6023064355900400049095375741895311360), (21, 6023064355900400049095375741895311360), (22, 6023064355900400049095375741895311360), (23, 6023064355900400049095375741895311360), (24, 6023064355900400049095375741895311360), (25, 6023064355900400049095375741895311360), (26, 6023064355900400049095375741895311360), (27, 6023064355900400049095375741895311360), (28, 6023064355900400049095375741895311360), (29, 6023064355900400049095375741895311360), (30, 6023064355900400049095375741895311360), (31, 6023064355900400049095375741895311360), (32, 6692972775752873699906967846516686848), (33, 6692972775752873699906967846516686848), (34, 6692972775752873699906967846516686848), (35, 6692972775752873699906967846516686848), (36, 6692972775752873699906967846516686848), (37, 6692972775752873699906967846516686848), (38, 6692972775752873699906967846516686848), (39, 6692972775752873699906967846516686848), (40, 6692972775752873699906967846516686848), (41, 6692972775752873699906967846516686848), (42, 6692972775752873699906967846516686848), (43, 6692972775752873699906967846516686848), (44, 6692972775752873699906967846516686848), (45, 6692972775752873699906967846516686848), (46, 6692972775752873699906967846516686848), (47, 6692972775752873699906967846516686848), (48, 7347212162676738778408347170536161280), (49, 7347212162676738778408347170536161280), (50, 7347212162676738778408347170536161280), (51, 7347212162676738778408347170536161280), (52, 7347212162676738778408347170536161280), (53, 7347212162676738778408347170536161280), (54, 7347212162676738778408347170536161280), (55, 7347212162676738778408347170536161280), (56, 7347212162676738778408347170536161280), (57, 7347212162676738778408347170536161280), (58, 7347212162676738778408347170536161280), (59, 7347212162676738778408347170536161280), (60, 7347212162676738778408347170536161280), (61, 7347212162676738778408347170536161280), (62, 7347212162676738778408347170536161280), (63, 7347212162676738778408347170536161280), (64, 5368834951725011767900533204413579264), (65, 5368834951725011767900533204413579264), (66, 5368834951725011767900533204413579264), (67, 5368834951725011767900533204413579264), (68, 5368834951725011767900533204413579264), (69, 5368834951725011767900533204413579264), (70, 5368834951725011767900533204413579264), (71, 5368834951725011767900533204413579264), (72, 5368834951725011767900533204413579264), (73, 5368834951725011767900533204413579264), (74, 5368834951725011767900533204413579264), (75, 5368834951725011767900533204413579264), (76, 5368834951725011767900533204413579264), (77, 5368834951725011767900533204413579264), (78, 5368834951725011767900533204413579264), (79, 5368834951725011767900533204413579264), (80, 6023064355900400049095375741895311360), (81, 6023064355900400049095375741895311360), (82, 6023064355900400049095375741895311360), (83, 6023064355900400049095375741895311360), (84, 6023064355900400049095375741895311360), (85, 6023064355900400049095375741895311360), (86, 6023064355900400049095375741895311360), (87, 6023064355900400049095375741895311360), (88, 6023064355900400049095375741895311360), (89, 6023064355900400049095375741895311360), (90, 6023064355900400049095375741895311360), (91, 6023064355900400049095375741895311360), (92, 6023064355900400049095375741895311360), (93, 6023064355900400049095375741895311360), (94, 6023064355900400049095375741895311360), (95, 6023064355900400049095375741895311360), (96, 9341084579968518065269693681833607168), (97, 9341084579968518065269693681833607168), (98, 9341084579968518065269693681833607168), (99, 9341084579968518065269693681833607168), (100, 9341084579968518065269693681833607168), (101, 9341084579968518065269693681833607168), (102, 9341084579968518065269693681833607168), (103, 9341084579968518065269693681833607168), (104, 9341084579968518065269693681833607168), (105, 9341084579968518065269693681833607168), (106, 9341084579968518065269693681833607168), (107, 9341084579968518065269693681833607168), (108, 9341084579968518065269693681833607168), (109, 9341084579968518065269693681833607168), (110, 9341084579968518065269693681833607168), (111, 9341084579968518065269693681833607168), (112, 9341084579968518065269693681833607168), (113, 9341084579968518065269693681833607168), (114, 9341084579968518065269693681833607168), (115, 9341084579968518065269693681833607168), (116, 9341084579968518065269693681833607168), (117, 9341084579968518065269693681833607168), (118, 9341084579968518065269693681833607168), (119, 9341084579968518065269693681833607168), (120, 9341084579968518065269693681833607168), (121, 9341084579968518065269693681833607168), (122, 9341084579968518065269693681833607168), (123, 9341084579968518065269693681833607168), (124, 9341084579968518065269693681833607168), (125, 9341084579968518065269693681833607168), (126, 9341084579968518065269693681833607168), (127, 9341084579968518065269693681833607168)]⟩
def compactReceipt2 : CompactReceipt compactLiftSeed where
  record := compactRowData2
  checked := by decide +kernel
  simple := by decide

private def compactRowPath3 : PathTable 10 := ⟨#[0, 178837218625, 0, 298089816865, 0, 0, 0, 581519517985, 0, 728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508219267090, 581519358610, 662372242450, 728121033490, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 726440970085, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 702351229225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def compactRowData3 : TriangleEightLift :=
  ⟨17903180071471, compactRowPath3, [1], 1, 0, [], tagBlocks [(0, 5368834951725011767900550796599623680), (1, 5399988732876220733671716182388899840), (2, 5368834951725011767900533204413579264), (3, 5399988732876220733671716182388899840), (4, 5368834951725011767900550796599623680), (5, 5399988732876220733671716182388899840), (6, 5368834951725011767900533204413579264), (7, 5399988732876220733671716182388899840), (8, 5368834951725011767900533204413579264), (9, 5399988732876220733671716182388899840), (10, 5368834951725011767900533204413579264), (11, 5399988732876220733671716182388899840), (12, 5368834951725011767900533204413579264), (13, 5399988732876220733671716182388899840), (14, 5368834951725011767900533204413579264), (15, 5399988732876220733671716182388899840), (16, 6023064355900400049095375741895311360), (17, 6023064355900400049095375741895311360), (18, 6023064355900400049095375741895311360), (19, 6023064355900400049095375741895311360), (20, 6023064355900400049095375741895311360), (21, 6023064355900400049095375741895311360), (22, 6023064355900400049095375741895311360), (23, 6023064355900400049095375741895311360), (24, 6023064355900400049095375741895311360), (25, 6023064355900400049095375741895311360), (26, 6023064355900400049095375741895311360), (27, 6023064355900400049095375741895311360), (28, 6023064355900400049095375741895311360), (29, 6023064355900400049095375741895311360), (30, 6023064355900400049095375741895311360), (31, 6023064355900400049095375741895311360), (32, 6692972775752873699906967846516686848), (33, 6692972775752873699906967846516686848), (34, 6692972775752873699906967846516686848), (35, 6692972775752873699906967846516686848), (36, 6692972775752873699906967846516686848), (37, 6692972775752873699906967846516686848), (38, 6692972775752873699906967846516686848), (39, 6692972775752873699906967846516686848), (40, 6692972775752873699906967846516686848), (41, 6692972775752873699906967846516686848), (42, 6692972775752873699906967846516686848), (43, 6692972775752873699906967846516686848), (44, 6692972775752873699906967846516686848), (45, 6692972775752873699906967846516686848), (46, 6692972775752873699906967846516686848), (47, 6692972775752873699906967846516686848), (48, 7347212162676738778408347170536161280), (49, 7347212162676738778408347170536161280), (50, 7347212162676738778408347170536161280), (51, 7347212162676738778408347170536161280), (52, 7347212162676738778408347170536161280), (53, 7347212162676738778408347170536161280), (54, 7347212162676738778408347170536161280), (55, 7347212162676738778408347170536161280), (56, 7347212162676738778408347170536161280), (57, 7347212162676738778408347170536161280), (58, 7347212162676738778408347170536161280), (59, 7347212162676738778408347170536161280), (60, 7347212162676738778408347170536161280), (61, 7347212162676738778408347170536161280), (62, 7347212162676738778408347170536161280), (63, 7347212162676738778408347170536161280), (64, 5368834951725011767900533204413579264), (65, 5399988732876220733671716182388899840), (66, 5368834951725011767900533204413579264), (67, 5399988732876220733671716182388899840), (68, 5368834951725011767900533204413579264), (69, 5399988732876220733671716182388899840), (70, 5368834951725011767900533204413579264), (71, 5399988732876220733671716182388899840), (72, 5368834951725011767900533204413579264), (73, 5399988732876220733671716182388899840), (74, 5368834951725011767900533204413579264), (75, 5399988732876220733671716182388899840), (76, 5368834951725011767900533204413579264), (77, 5399988732876220733671716182388899840), (78, 5368834951725011767900533204413579264), (79, 5399988732876220733671716182388899840), (80, 6023064355900400049095375741895311360), (81, 6023064355900400049095375741895311360), (82, 6023064355900400049095375741895311360), (83, 6023064355900400049095375741895311360), (84, 6023064355900400049095375741895311360), (85, 6023064355900400049095375741895311360), (86, 6023064355900400049095375741895311360), (87, 6023064355900400049095375741895311360), (88, 6023064355900400049095375741895311360), (89, 6023064355900400049095375741895311360), (90, 6023064355900400049095375741895311360), (91, 6023064355900400049095375741895311360), (92, 6023064355900400049095375741895311360), (93, 6023064355900400049095375741895311360), (94, 6023064355900400049095375741895311360), (95, 6023064355900400049095375741895311360), (96, 9341084579968518065269693681833607168), (97, 9341084579968518065269693681833607168), (98, 9341084579968518065269693681833607168), (99, 9341084579968518065269693681833607168), (100, 9341084579968518065269693681833607168), (101, 9341084579968518065269693681833607168), (102, 9341084579968518065269693681833607168), (103, 9341084579968518065269693681833607168), (104, 9341084579968518065269693681833607168), (105, 9341084579968518065269693681833607168), (106, 9341084579968518065269693681833607168), (107, 9341084579968518065269693681833607168), (108, 9341084579968518065269693681833607168), (109, 9341084579968518065269693681833607168), (110, 9341084579968518065269693681833607168), (111, 9341084579968518065269693681833607168), (112, 9341084579968518065269693681833607168), (113, 9341084579968518065269693681833607168), (114, 9341084579968518065269693681833607168), (115, 9341084579968518065269693681833607168), (116, 9341084579968518065269693681833607168), (117, 9341084579968518065269693681833607168), (118, 9341084579968518065269693681833607168), (119, 9341084579968518065269693681833607168), (120, 9341084579968518065269693681833607168), (121, 9341084579968518065269693681833607168), (122, 9341084579968518065269693681833607168), (123, 9341084579968518065269693681833607168), (124, 9341084579968518065269693681833607168), (125, 9341084579968518065269693681833607168), (126, 9341084579968518065269693681833607168), (127, 9341084579968518065269693681833607168)]⟩
def compactReceipt3 : CompactReceipt compactLiftSeed where
  record := compactRowData3
  checked := by decide +kernel
  simple := by decide

private def compactRowPath4 : PathTable 10 := ⟨#[0, 178837218625, 0, 298089816865, 0, 0, 0, 581519909665, 0, 728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508225533970, 581519909650, 662372242450, 728121033490, 0, 0, 0, 298089261475, 0, 0, 0, 581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0, 0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0, 444690800965, 0, 0, 0, 726975743845, 0, 0, 0, 0, 0, 0, 517983048790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0, 0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 702351229225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def compactRowData4 : TriangleEightLift :=
  ⟨17905327555119, compactRowPath4, [1], 1, 0, [], tagBlocks [(0, 5368834951725011767900550796599623680), (1, 5399988732876220733671716182388899840), (2, 5368834951725011767900533204413579264), (3, 5399988732876220733671716182388899840), (4, 5368834951725011767900550805189558272), (5, 5399988732876220733671716182388899840), (6, 5368834951725011767900533204413579264), (7, 5399988732876220733671716182388899840), (8, 5368834951725011767900533204413579264), (9, 5399988732876220733671716182388899840), (10, 5368834951725011767900533204413579264), (11, 5399988732876220733671716182388899840), (12, 5368834951725011767900533204413579264), (13, 5399988732876220733671716182388899840), (14, 5368834951725011767900533204413579264), (15, 5399988732876220733671716182388899840), (16, 6023064355900400049095375741895311360), (17, 6023064355900400049095375741895311360), (18, 6023064355900400049095375741895311360), (19, 6023064355900400049095375741895311360), (20, 6023064355900400049095375741895311360), (21, 6023064355900400049095375741895311360), (22, 6023064355900400049095375741895311360), (23, 6023064355900400049095375741895311360), (24, 6023064355900400049095375741895311360), (25, 6023064355900400049095375741895311360), (26, 6023064355900400049095375741895311360), (27, 6023064355900400049095375741895311360), (28, 6023064355900400049095375741895311360), (29, 6023064355900400049095375741895311360), (30, 6023064355900400049095375741895311360), (31, 6023064355900400049095375741895311360), (32, 6692972775752873699906967846516686848), (33, 6724127032273057751264176385755709440), (34, 6692972775752873699906967846516686848), (35, 6724127032273057751264176385755709440), (36, 6692972775752873699906967846516686848), (37, 6724127032273057751264176385755709440), (38, 6692972775752873699906967846516686848), (39, 6724127032273057751264176385755709440), (40, 6692972775752873699906967846516686848), (41, 6724127032273057751264176385755709440), (42, 6692972775752873699906967846516686848), (43, 6724127032273057751264176385755709440), (44, 6692972775752873699906967846516686848), (45, 6724127032273057751264176385755709440), (46, 6692972775752873699906967846516686848), (47, 6724127032273057751264176385755709440), (48, 7347212162676738778408347170536161280), (49, 7347212162676738778408347170536161280), (50, 7347212162676738778408347170536161280), (51, 7347212162676738778408347170536161280), (52, 7347212162676738778408347170536161280), (53, 7347212162676738778408347170536161280), (54, 7347212162676738778408347170536161280), (55, 7347212162676738778408347170536161280), (56, 7347212162676738778408347170536161280), (57, 7347212162676738778408347170536161280), (58, 7347212162676738778408347170536161280), (59, 7347212162676738778408347170536161280), (60, 7347212162676738778408347170536161280), (61, 7347212162676738778408347170536161280), (62, 7347212162676738778408347170536161280), (63, 7347212162676738778408347170536161280), (64, 5368834951725011767900533204413579264), (65, 5399988732876220733671716182388899840), (66, 5368834951725011767900533204413579264), (67, 5399988732876220733671716182388899840), (68, 5368834951725011767900533204413579264), (69, 5399988732876220733671716182388899840), (70, 5368834951725011767900533204413579264), (71, 5399988732876220733671716182388899840), (72, 5368834951725011767900533204413579264), (73, 5399988732876220733671716182388899840), (74, 5368834951725011767900533204413579264), (75, 5399988732876220733671716182388899840), (76, 5368834951725011767900533204413579264), (77, 5399988732876220733671716182388899840), (78, 5368834951725011767900533204413579264), (79, 5399988732876220733671716182388899840), (80, 6023064355900400049095375741895311360), (81, 6023064355900400049095375741895311360), (82, 6023064355900400049095375741895311360), (83, 6023064355900400049095375741895311360), (84, 6023064355900400049095375741895311360), (85, 6023064355900400049095375741895311360), (86, 6023064355900400049095375741895311360), (87, 6023064355900400049095375741895311360), (88, 6023064355900400049095375741895311360), (89, 6023064355900400049095375741895311360), (90, 6023064355900400049095375741895311360), (91, 6023064355900400049095375741895311360), (92, 6023064355900400049095375741895311360), (93, 6023064355900400049095375741895311360), (94, 6023064355900400049095375741895311360), (95, 6023064355900400049095375741895311360), (96, 9341084579968518065269693681833607168), (97, 9341084579968518065269693681833607168), (98, 9341084579968518065269693681833607168), (99, 9341084579968518065269693681833607168), (100, 9341084579968518065269693681833607168), (101, 9341084579968518065269693681833607168), (102, 9341084579968518065269693681833607168), (103, 9341084579968518065269693681833607168), (104, 9341084579968518065269693681833607168), (105, 9341084579968518065269693681833607168), (106, 9341084579968518065269693681833607168), (107, 9341084579968518065269693681833607168), (108, 9341084579968518065269693681833607168), (109, 9341084579968518065269693681833607168), (110, 9341084579968518065269693681833607168), (111, 9341084579968518065269693681833607168), (112, 9341084579968518065269693681833607168), (113, 9341084579968518065269693681833607168), (114, 9341084579968518065269693681833607168), (115, 9341084579968518065269693681833607168), (116, 9341084579968518065269693681833607168), (117, 9341084579968518065269693681833607168), (118, 9341084579968518065269693681833607168), (119, 9341084579968518065269693681833607168), (120, 9341084579968518065269693681833607168), (121, 9341084579968518065269693681833607168), (122, 9341084579968518065269693681833607168), (123, 9341084579968518065269693681833607168), (124, 9341084579968518065269693681833607168), (125, 9341084579968518065269693681833607168), (126, 9341084579968518065269693681833607168), (127, 9341084579968518065269693681833607168)]⟩
def compactReceipt4 : CompactReceipt compactLiftSeed where
  record := compactRowData4
  checked := by decide +kernel
  simple := by decide


end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group25_pathCells0 : List (Option (WordWitness 11)) := [
  none, some w339, none, some w20, none, none, some w6776, none, none, none, some w1001, none,
  none, some w216, some w19, some w7184, none, some w7685, none, none, some w253, some w315, none, none,
  none, none, some w6763, none, none, none, none, some w305, some w45353, none, none, none,
  none, some w221, none, some w552, none, none, none, none, none, none, none, none,
  none, some w223, none, none, none, some w7713, some w5190, none, none, none, none, none,
  none, some w224, none, none, none, some w3501, none, none, none, none, none, none,
  none, some w229, none, none, some w3635, none, none, none, none, none, none, none,
  none, some w230, none, some w5191, none, none, none, none, none, none, none, none,
  none, some w238, none, none, none, none, none, none, none, none, none, none,
  none, some w45356, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, none, none, some w7104, none, none, none,
  none, none, none, some w71, some w33, none, none, some w8174, some w371, some w270, none, none,
  none, none, some w6624, none, none, none, none, some w434, some w294, some w766, none, none,
  none, none, some w637, some w257, some w1040, some w748, none, some w7625, none, none, none, none,
  none, none, some w735, some w261, none, some w8187, some w8224, none, none, none, none, none,
  none, none, some w777, some w271, none, none, some w4259, none, none, none, none, none,
  none, none, some w791, some w278, none, some w4921, none, none, none, none, none, none,
  none, none, some w701, some w262, some w10784, none, none, none, none, none, none, none,
  none, none, some w560, some w39872, none, none, none, none, none, none, none, none,
  none, none, some w39865, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3892, none, none, some w34300, none, none, none, none, none,
  none, none, none, none, none, some w34292
]
private def group25_pathWords0 : PathTable 11 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0, 0, 774544857649, 0,
  0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0, 0, 728121033010, 774544857650, 0, 0,
  0, 0, 361086028195, 0, 0, 0, 0, 728121032995, 773402888611, 0, 0, 0,
  0, 371390558740, 0, 517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 0, 728120832325, 773423990629, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 0, 0, 773399943286, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 0, 774539291015, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 774539131544, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 773415401626, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36946732353, 0, 0, 0,
  0, 0, 0, 18630613554, 23211909906, 0, 0, 36946658658, 40926265650, 45507564562, 0, 0,
  0, 0, 17488644515, 0, 0, 0, 0, 40926265635, 45507564563, 48409053603, 0, 0,
  0, 0, 23211909908, 27793175060, 32373941844, 36946650708, 0, 45507552020, 0, 0, 0, 0,
  0, 0, 27793174853, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 0, 0, 48338999414, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 0, 48337496455, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 48408705688, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 48338462601, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 48337680538, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165671, 0, 0, 3021187463, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 3021153912
]⟩

private def group25_seed0 : TriangleEightLiftSeed :=
  {
    report := ⟨299376535685647, group25_pathWords0, 3, [6, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords0.checked 299376535685647 = true from checked_of_cells (cells := group25_pathCells0) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells1 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, some w43060, none, some w61, none, none,
  none, none, some w19, none, none, none, some w43047, none, none, none, none, none,
  none, some w41121, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, some w10897, some w9842, none, some w44659, some w405, none, none, none, none,
  none, some w40, some w8302, none, some w43550, some w44658, some w487, none, none, none, none, none,
  none, some w42, none, none, none, none, none, none, none, none, none, none,
  none, some w43, none, none, some w660, none, none, none, none, none, none, none,
  none, some w46, none, some w587, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10554, none, some w138, some w29, none, none, none, some w108, some w64, some w375,
  none, none, some w10560, some w71, some w33, none, none, none, some w38059, some w21434, some w409, none,
  none, none, none, none, none, none, none, some w36, some w21433, none, none, none,
  none, none, some w95, some w57, none, some w13793, some w37848, some w38992, some w668, none, none, none,
  none, none, some w99, some w54, some w37054, some w37847, none, some w533, none, none, none, none,
  none, none, some w101, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, none, none, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w20138, none, some w1666, none, none, none, none, none, none,
  none, none, none, none, some w2407
]
private def group25_pathWords1 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591147587249, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 591147001154, 0, 0, 0, 0, 0,
  0, 283927611811, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 517983024724, 591147415124, 0, 728121414436, 783707418916, 0, 0, 0, 0,
  0, 444690797125, 517983050597, 0, 654826353221, 728121414213, 783707419205, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 783095671175, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 783095511704, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004977, 0, 18630613553, 23211909921, 0, 0, 0, 40926265905, 45507564577, 48981713697,
  0, 0, 15729126162, 18630613554, 23211909906, 0, 0, 0, 41391187266, 45507588402, 48981713682, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45507588387, 0, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 36946687572, 40926647076, 45507588388, 48981713700, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36351062597, 40926646853, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2586949240, 0, 2971948664, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 3058967465
]⟩

private def group25_seed1 : TriangleEightLiftSeed :=
  {
    report := ⟨1178985837904407, group25_pathWords1, 3, [7, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 19,
    validPaths := (show group25_pathWords1.checked 1178985837904407 = true from checked_of_cells (cells := group25_pathCells1) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells2 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w41655, none, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, some w44269, none, none, none,
  none, none, none, some w41649, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, none, some w7701, some w7707, some w300, none, none, none, none,
  none, some w40, none, none, some w6352, none, some w356, none, none, none, none, none,
  none, some w42, none, none, some w44693, some w447, none, none, none, none, none, none,
  none, some w43, some w43671, some w44692, some w544, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w338, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w35049, some w138, some w29, none, none, none, some w108, some w64, some w1179,
  none, none, some w48, some w7547, some w33, none, none, none, none, none, none, none,
  none, none, some w7546, some w35403, none, none, none, some w36, some w102, some w364, none, none,
  none, none, some w35509, some w57, none, none, none, some w8890, none, none, none, none,
  none, none, some w35993, some w54, none, some w12011, some w39022, some w561, none, none, none, none,
  none, none, some w36688, some w55, some w37921, some w39021, some w732, none, none, none, none, none,
  none, none, some w37555, some w60, none, none, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, some w595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w33221, none, none, none, none, some w2628, none, none, none,
  none, none, none, none, none, none, none, some w3743
]
private def group25_pathWords2 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833329, 0, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 700541527362, 0, 0, 0,
  0, 0, 0, 434900797859, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 662259136084, 700645406292, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 662265628517, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 728182760534, 792860894294, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 655807890791, 728182703463, 792860968295, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 792259207482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548657, 18630613553, 23211909921, 0, 0, 0, 40926265905, 45507564577, 49516200497,
  0, 0, 15729124674, 18630619442, 23211909906, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 18630619427, 22583937443, 0, 0, 0, 40926265875, 45507564579, 49516200467, 0, 0,
  0, 0, 23212004132, 27793174820, 0, 0, 0, 43783845460, 0, 0, 0, 0,
  0, 0, 27794682437, 32373936709, 0, 41391196005, 45511422533, 49553805893, 0, 0, 0, 0,
  0, 0, 32398058582, 36946650198, 40987993174, 45511418966, 49553810518, 0, 0, 0, 0, 0,
  0, 0, 37332600167, 41390589287, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 49516200506, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1737167429, 0, 0, 0, 0, 3097113157, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2973407350
]⟩

private def group25_seed2 : TriangleEightLiftSeed :=
  {
    report := ⟨4556685558432279, group25_pathWords2, 3, [4, 5, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 19,
    validPaths := (show group25_pathWords2.checked 4556685558432279 = true from checked_of_cells (cells := group25_pathCells2) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells3 : List (Option (WordWitness 11)) := [
  none, some w339, none, some w20, none, none, none, none, some w6353, none, some w46149, none,
  none, some w216, some w19, none, none, some w7194, none, some w7210, some w253, some w1683, none, none,
  none, none, none, none, some w6339, none, none, some w305, some w1613, none, none, none,
  none, some w221, none, none, none, some w534, none, some w3948, none, none, none, none,
  none, some w223, none, none, none, none, none, none, none, none, none, none,
  none, some w224, none, none, none, some w46210, none, none, none, none, none, none,
  none, some w229, none, some w6793, some w46209, none, none, none, none, none, none, none,
  none, some w230, none, some w1417, none, none, none, none, none, none, none, none,
  none, some w238, some w1839, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, none, none, none, none, some w7617, some w3784,
  none, none, none, some w71, some w33, some w8135, none, none, some w371, some w270, none, none,
  none, none, none, none, some w6252, none, none, some w434, some w294, none, none, none,
  none, none, some w637, some w257, none, none, some w999, some w737, some w4933, none, none, none,
  none, none, some w735, some w261, none, some w778, none, some w40963, none, none, none, none,
  none, none, some w777, some w271, none, some w6710, some w40962, none, none, none, none, none,
  none, none, some w791, some w278, some w7133, some w1612, none, none, none, none, none, none,
  none, none, some w701, some w262, some w1939, none, none, none, none, none, none, none,
  none, none, some w560, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w20062, none, none, none, some w7539, none, none, none, none,
  none, none, none, none, none, none, some w9572
]
private def group25_pathWords3 : PathTable 11 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665, 0, 799711651137, 0,
  0, 251665994770, 298089816850, 0, 0, 508216715650, 0, 662251595650, 728121033010, 801421808658, 0, 0,
  0, 0, 0, 0, 508216641955, 0, 0, 728121032995, 801421808659, 0, 0, 0,
  0, 371390558740, 0, 0, 0, 662249698900, 0, 799688652372, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 0, 0, 801416352854, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 728033740135, 801416234343, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 799704110712, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 799690549129, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0, 0, 43797407041, 50088863041,
  0, 0, 0, 18630613554, 23211909906, 27180378498, 0, 0, 40926265650, 45507564562, 0, 0,
  0, 0, 0, 0, 27180304803, 0, 0, 40926265635, 45507564563, 0, 0, 0,
  0, 0, 23211909908, 27793175060, 0, 0, 41392043604, 43774408276, 49981978196, 0, 0, 0,
  0, 0, 27793174853, 32373940549, 0, 41390606181, 0, 50088522053, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 0, 45502108758, 50088514646, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 45501990247, 49981506919, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 49980659320, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2015564886, 0, 0, 0, 3123844182, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 3123791207
]⟩

private def group25_seed3 : TriangleEightLiftSeed :=
  {
    report := ⟨18032300072649231, group25_pathWords3, 3, [5, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords3.checked 18032300072649231 = true from checked_of_cells (cells := group25_pathCells3) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells4 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1384, some w2644, none, none, none, some w61, none, none,
  none, some w216, some w19, some w1383, some w2947, none, none, none, some w253, some w1941, none, none,
  none, some w2418, none, none, none, none, none, some w30, some w1965, none, none, none,
  none, some w221, some w543, none, none, none, some w2580, some w300, none, none, none, none,
  none, some w16750, none, none, none, none, some w356, none, none, none, none, none,
  none, some w16780, none, none, none, some w3940, none, none, none, none, none, none,
  none, some w16823, none, none, some w14319, none, none, none, none, none, none, none,
  none, some w16865, none, none, none, none, none, none, none, none, none, none,
  none, some w16887, some w220, none, none, none, none, none, none, none, none, none,
  none, some w2793, none, none, none, none, none, none, none, none, none, none,
  none, none, some w747, some w742, some w138, some w29, some w2010, some w5123, none, some w108, some w64, none,
  none, none, some w48, some w71, some w33, some w1963, some w5663, none, some w371, some w270, none, none,
  none, none, some w876, none, none, none, none, some w36, some w674, none, none, none,
  none, none, some w637, some w257, some w941, none, some w3221, some w2719, none, none, none, none,
  none, none, some w492, some w16218, none, none, none, some w533, none, none, none, none,
  none, none, some w556, some w16276, none, none, some w521, none, none, none, none, none,
  none, none, some w605, some w16333, none, some w4079, none, none, none, none, none, none,
  none, none, some w640, some w16361, some w249, none, none, none, none, none, none, none,
  none, none, some w677, some w2193, none, none, none, none, none, none, none, none,
  none, none, some w5149, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6605, none, none, none, some w3743, none, none, none, none,
  none, none, none, none, none, none, some w1755
]
private def group25_pathWords4 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 0, 0, 728121033265, 0, 0,
  0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 0, 0, 728121033010, 761192281682, 0, 0,
  0, 279800416675, 0, 0, 0, 0, 0, 728121033235, 760836753827, 0, 0, 0,
  0, 371390558740, 444690797140, 0, 0, 0, 728121025300, 761192281684, 0, 0, 0, 0,
  0, 444690797605, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982995030, 0, 0, 0, 761320347766, 0, 0, 0, 0, 0, 0,
  0, 591146526055, 0, 0, 761369176455, 0, 0, 0, 0, 0, 0, 0,
  0, 662251394680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700417664905, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761053739162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175105, 32373941569, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373937234, 0, 40926265650, 45507564562, 0, 0,
  0, 0, 17807411619, 0, 0, 0, 0, 40926265875, 45507564051, 0, 0, 0,
  0, 0, 23211909908, 27793175060, 32373936724, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 0, 27793174821, 32373937189, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373936726, 36946657878, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946650471, 41390712167, 0, 47582521735, 0, 0, 0, 0, 0, 0,
  0, 0, 41390593656, 43776104056, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774207881, 47565858697, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47552297114, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371350, 0, 0, 0, 2973407350, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2972861799
]⟩

private def group25_seed4 : TriangleEightLiftSeed :=
  {
    report := ⟨53085931061919, group25_pathWords4, 3, [5, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords4.checked 53085931061919 = true from checked_of_cells (cells := group25_pathCells4) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells5 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w670, some w562, some w42411, none, none, some w22755, none, none,
  none, none, some w19, some w669, none, none, none, none, some w22754, some w2867, none, none,
  none, none, none, none, none, none, none, some w30, some w2866, none, none, none,
  none, some w45, none, none, none, none, some w494, some w300, none, none, none, none,
  none, some w40, some w1042, none, none, some w44650, some w2013, none, none, none, none, none,
  none, some w42, none, none, none, none, none, none, none, none, none, none,
  none, some w43, none, none, some w2275, none, none, none, none, none, none, none,
  none, some w46, none, some w44907, none, none, none, none, none, none, none, none,
  none, some w49, some w22780, none, none, none, none, none, none, none, none, none,
  none, some w4296, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1255, some w1256, some w980, some w29, none, some w706, some w37325, some w21182, some w435, none,
  none, none, some w48, some w979, some w33, some w831, some w36540, none, some w21181, some w438, none, none,
  none, none, none, none, none, none, none, some w36, some w1105, none, none, none,
  none, none, some w95, some w57, none, none, some w500, some w718, some w4920, none, none, none,
  none, none, some w99, some w54, some w1352, some w37829, some w38990, some w533, none, none, none, none,
  none, none, some w861, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w900, some w60, none, none, none, none, none, none, none, none,
  none, none, some w1006, some w58, some w21475, none, none, none, none, none, none, none,
  none, none, some w1098, some w2320, none, none, none, none, none, none, none, none,
  none, none, some w7632, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8109, some w5640, none, none, none, none, none, none, none,
  none, none, none, some w33991
]
private def group25_pathWords5 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 0, 728120972065, 0, 0,
  0, 0, 298089816850, 362514326290, 0, 0, 0, 0, 728120972050, 761192281666, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760819976611, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 728121028900, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 517982987365, 0, 0, 728120959285, 761192281669, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760818674055, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760819825304, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 760801945481, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052690586, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373953569, 36946928673, 40926204705, 45507564321, 0,
  0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32373954114, 0, 40926204690, 45507564306, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45507559955, 0, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 40926261540, 45507564324, 47574517604, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36946650213, 40926191925, 45507559989, 47574517605, 0, 0, 0, 0,
  0, 0, 32373936710, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946650215, 41390589287, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589560, 43774137976, 47550121592, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774142345, 47565793161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551248538, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2737072009, 2971953033, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2971952442
]⟩

private def group25_seed5 : TriangleEightLiftSeed :=
  {
    report := ⟨53085931070231, group25_pathWords5, 3, [8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords5.checked 53085931070231 = true from checked_of_cells (cells := group25_pathCells5) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells6 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1384, some w991, none, some w3042, none, some w61, none, none,
  none, some w216, some w19, some w1383, some w3359, none, some w3243, none, some w253, none, none, none,
  none, none, none, some w2859, none, none, none, some w30, some w2324, none, none, none,
  none, some w221, none, none, some w539, none, none, some w300, none, none, none, none,
  none, some w223, none, some w22420, none, none, some w1682, none, none, none, none, none,
  none, some w224, none, none, some w2792, some w3940, none, none, none, none, none, none,
  none, some w229, none, none, none, none, none, none, none, none, none, none,
  none, some w230, none, none, none, none, none, none, none, none, none, none,
  none, some w238, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, some w2010, none, none, some w108, some w64, none,
  none, none, some w48, some w71, some w33, some w1963, none, none, some w371, some w270, none, none,
  none, none, none, some w3457, some w848, none, none, some w36, some w294, some w39584, none, none,
  none, none, some w637, some w257, none, some w1097, some w910, none, some w1783, none, none, none,
  none, none, some w735, some w261, some w816, some w21239, some w3228, some w533, none, none, none, none,
  none, none, some w777, some w271, some w3107, some w3470, some w521, none, none, none, none, none,
  none, none, some w791, some w278, none, some w4079, none, none, none, none, none, none,
  none, none, some w701, some w262, some w249, none, none, none, none, none, none, none,
  none, none, some w560, some w652, none, none, none, none, none, none, none, none,
  none, none, some w16478, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w20167, some w7048, none, none, none, none, none, none, none,
  none, none, none, some w34055
]
private def group25_pathWords6 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591147787585, 0, 728121033265, 0, 0,
  0, 251665994770, 298089816850, 371390558530, 434886056050, 0, 591146538610, 0, 728121033010, 0, 0, 0,
  0, 0, 0, 434884807075, 0, 0, 0, 728121033235, 761373624739, 0, 0, 0,
  0, 371390558740, 0, 0, 591146415700, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690800965, 0, 591146526565, 0, 0, 761192280645, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 0, 728116696150, 761320347766, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 0, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0, 0, 40926265650, 45507564562, 0, 0,
  0, 0, 0, 22567946659, 27181681059, 0, 0, 40926265875, 45507564563, 47582775715, 0, 0,
  0, 0, 23211909908, 27793175060, 0, 36946736724, 41390601812, 0, 47574517540, 0, 0, 0,
  0, 0, 27793174853, 32373940549, 36946650981, 41390712677, 45507293509, 47574517605, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 0, 47582521735, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47585849914, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2736007049, 2974115721, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2972874906
]⟩

private def group25_seed6 : TriangleEightLiftSeed :=
  {
    report := ⟨53085931127327, group25_pathWords6, 3, [8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords6.checked 53085931127327 = true from checked_of_cells (cells := group25_pathCells6) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells7 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1384, none, some w779, none, some w6353, some w61, none, none,
  none, some w216, some w19, some w1383, none, some w7194, none, some w7210, some w253, none, none, none,
  none, none, none, none, some w6339, none, none, some w30, some w2324, none, none, none,
  none, some w221, none, none, none, some w534, none, some w300, none, none, none, none,
  none, some w223, none, none, some w22605, none, some w356, none, none, none, none, none,
  none, some w224, none, none, none, some w1430, none, none, none, none, none, none,
  none, some w229, none, some w6793, none, none, none, none, none, none, none, none,
  none, some w230, none, none, none, none, none, none, none, none, none, none,
  none, some w238, some w220, none, none, none, none, none, none, none, none, none,
  none, some w45160, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, some w1033, none, none, some w108, some w64, none,
  none, none, some w48, some w71, some w33, some w1963, none, none, some w371, some w270, none, none,
  none, none, none, none, some w6252, some w716, none, some w36, some w294, some w39588, none, none,
  none, none, some w637, some w257, none, none, some w999, some w737, some w2272, none, none, none,
  none, none, some w735, some w261, none, some w778, some w21324, some w1565, none, none, none, none,
  none, none, some w777, some w271, some w21240, some w6710, some w521, none, none, none, none, none,
  none, none, some w791, some w278, some w7133, some w4079, none, none, none, none, none, none,
  none, none, some w701, some w262, some w249, none, none, none, none, none, none, none,
  none, none, some w560, some w652, none, none, none, none, none, none, none, none,
  none, none, some w3915, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w13544, none, some w13570, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7048
]
private def group25_pathWords7 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 0, 662272697665, 728121033265, 0, 0,
  0, 251665994770, 298089816850, 371390558530, 0, 508216715650, 0, 662251595650, 728121033010, 0, 0, 0,
  0, 0, 0, 0, 508216641955, 0, 0, 728121033235, 761373624739, 0, 0, 0,
  0, 371390558740, 0, 0, 0, 662249698900, 0, 761192281684, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 662251407205, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 0, 0, 761192260694, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 728033740135, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761373622842, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27181750833, 0, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0, 0, 40926265650, 45507564562, 0, 0,
  0, 0, 0, 0, 27180304803, 31763630499, 0, 40926265875, 45507564563, 47585851427, 0, 0,
  0, 0, 23211909908, 27793175060, 0, 0, 41392043604, 43774408276, 47566059092, 0, 0, 0,
  0, 0, 27793174853, 32373940549, 0, 41390606181, 43776116581, 47574516293, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 41390712950, 45502108758, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 45501990247, 47582521735, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47585851546, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2587002725, 0, 2972878693, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2974115721
]⟩

private def group25_seed7 : TriangleEightLiftSeed :=
  {
    report := ⟨53085935256095, group25_pathWords7, 3, [4, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords7.checked 53085935256095 = true from checked_of_cells (cells := group25_pathCells7) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells8 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w4723, some w779, none, none, some w61, none, none,
  none, none, some w19, none, some w3616, none, none, none, none, some w5187, none, none,
  none, some w5725, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, some w2235, some w22227, none, some w22607, some w4104, some w300, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, some w22606, none, some w1430, none, none, none, none, none, none,
  none, some w43, none, none, some w7730, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2629, none, some w138, some w29, some w1033, some w6653, none, some w108, some w64, none,
  none, none, some w1883, some w71, some w33, none, some w4681, none, some w21241, some w3229, none, none,
  none, none, none, none, none, some w16177, none, some w36, some w3473, some w21563, none, none,
  none, none, some w95, some w57, some w2717, none, some w4902, some w4073, some w2272, none, none, none,
  none, none, some w1806, some w54, none, some w778, none, some w1565, none, none, none, none,
  none, none, some w2158, some w55, none, some w21325, some w521, none, none, none, none, none,
  none, none, some w2159, some w60, some w16396, none, none, none, none, none, none, none,
  none, none, some w2190, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w2191, some w652, none, none, none, none, none, none, none, none,
  none, none, some w21564, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w20210, some w20291, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w20290
]
private def group25_pathWords8 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 444690797890, 0, 0, 0, 0, 761659955762, 0, 0,
  0, 283826948515, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 444690800980, 508168935460, 0, 662252714020, 728121021220, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 662252562550, 0, 761192260694, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 761620834695, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27181750833, 32373941329, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474, 0, 41390794626, 45507563826, 0, 0,
  0, 0, 0, 0, 0, 31760484771, 0, 40926265875, 45507563811, 47601322403, 0, 0,
  0, 0, 23211909924, 27793174820, 32373940564, 0, 40926253860, 45507563812, 47566059092, 0, 0, 0,
  0, 0, 27793175061, 32373936709, 0, 41390606181, 0, 47574516293, 0, 0, 0, 0,
  0, 0, 32373940566, 36946650198, 0, 43777271926, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946711911, 41390589287, 45502109031, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 41391576696, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43789936521, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47603745338, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843881812, 2975234084, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2975082650
]⟩

private def group25_seed8 : TriangleEightLiftSeed :=
  {
    report := ⟨53085935256151, group25_pathWords8, 3, [3, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 14,
    validPaths := (show group25_pathWords8.checked 53085935256151 = true from checked_of_cells (cells := group25_pathCells8) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells9 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w670, none, some w892, none, none, some w61, none, none,
  none, none, some w19, some w669, none, some w891, none, none, none, some w2867, none, none,
  none, none, none, none, none, none, none, some w30, some w2866, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, some w1042, none, some w1180, none, some w2013, none, none, none, none, none,
  none, some w42, none, none, none, some w3939, none, none, none, none, none, none,
  none, some w43, none, none, some w44869, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w4296, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1255, some w1256, some w980, some w35481, some w1083, some w36204, none, some w108, some w64, none,
  none, none, some w48, some w979, some w35480, some w1087, some w36203, none, none, none, none, none,
  none, none, none, none, none, none, none, some w36, some w1105, none, none, none,
  none, none, some w95, some w57, none, none, none, none, some w4920, none, none, none,
  none, none, some w99, some w54, some w1352, some w1809, some w1409, some w5708, none, none, none, none,
  none, none, some w861, some w55, some w1721, none, some w39229, none, none, none, none, none,
  none, none, some w900, some w60, none, some w39574, none, none, none, none, none, none,
  none, none, some w1006, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1098, some w2320, none, none, none, none, none, none, none, none,
  none, none, some w7632, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10502, none, some w13584, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5640
]
private def group25_pathWords9 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 362514326290, 0, 508224447250, 0, 0, 0, 761192281666, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760819976611, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 517982987365, 0, 662249441125, 0, 761192281669, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 760807523414, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760807523431, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052690586, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23161578273, 27188110113, 31751512865, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18916942610, 23161578258, 27188110098, 31751512850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45507559955, 0, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 0, 0, 47574517604, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36946650213, 41391785829, 43774150501, 47550470213, 0, 0, 0, 0,
  0, 0, 32373936710, 36946650198, 41390590070, 0, 47550470214, 0, 0, 0, 0, 0,
  0, 0, 36946650215, 41390589287, 0, 47574516839, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589560, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774142345, 47565793161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551248538, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911845, 0, 2973407301, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2971953033
]⟩

private def group25_seed9 : TriangleEightLiftSeed :=
  {
    report := ⟨53085947847191, group25_pathWords9, 3, [4, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 19,
    validPaths := (show group25_pathWords9.checked 53085947847191 = true from checked_of_cells (cells := group25_pathCells9) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells10 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w41414, some w682, some w892, none, none, some w61, none, none,
  none, none, some w19, some w41413, some w681, some w891, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, some w1020, some w1180, none, some w3249, none, none, none, none, none,
  none, some w42, none, none, none, some w3500, none, none, none, none, none, none,
  none, some w43, none, none, some w5745, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w815, some w1083, some w2411, none, some w108, some w64, none,
  none, none, some w48, some w71, some w830, some w1087, some w1517, none, none, none, some w3477, none,
  none, none, none, none, none, none, none, some w36, some w102, some w3022, none, none,
  none, none, some w95, some w57, none, none, none, none, some w7629, none, none, none,
  none, none, some w99, some w54, some w1701, some w1427, some w1409, some w3232, none, none, none, none,
  none, none, some w101, some w55, some w1721, none, some w6725, none, none, none, none, none,
  none, none, some w105, some w60, none, some w39230, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, some w5712, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w13543, none, some w13584, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5641
]
private def group25_pathWords10 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 591146403685, 662249441125, 0, 760807524165, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 761192281174, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 761192269159, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27188110113, 31764027953, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954, 0, 0, 0, 47574517570, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45507564579, 47551318435, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 0, 0, 47550470260, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36946724709, 41390589797, 43774150501, 47574517573, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41390590070, 0, 47574516822, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 47550470215, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565797530, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586986341, 0, 2973407301, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2972862345
]⟩

private def group25_seed10 : TriangleEightLiftSeed :=
  {
    report := ⟨53085948101143, group25_pathWords10, 3, [4, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group25_pathWords10.checked 53085948101143 = true from checked_of_cells (cells := group25_pathCells10) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells11 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w14149, some w892, none, none, some w61, none, none,
  none, none, some w19, none, some w14148, some w891, none, none, none, some w2952, none, none,
  none, none, none, none, none, none, none, some w30, some w2865, none, none, none,
  none, some w45, some w953, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, none, some w1180, none, some w356, none, none, none, none, none,
  none, some w42, some w1050, some w14229, none, some w3939, none, none, none, none, none, none,
  none, some w43, none, none, some w44868, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w3372, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1236, some w1192, some w1086, some w29, some w1083, some w20794, none, some w108, some w64, none,
  none, none, some w48, some w1095, some w33, some w1087, some w20793, none, none, none, none, none,
  none, none, none, none, none, none, none, some w36, some w1063, none, none, none,
  none, none, some w1246, some w57, none, none, none, none, some w4919, none, none, none,
  none, none, some w99, some w54, none, some w1809, some w1409, some w5708, none, none, none, none,
  none, none, some w101, some w55, some w38071, some w13861, some w6725, none, none, none, none, none,
  none, none, some w899, some w60, none, some w39573, none, none, none, none, none, none,
  none, none, some w923, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1048, some w2319, none, none, none, none, none, none, none, none,
  none, none, some w5711, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1475, none, some w33997, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9538
]
private def group25_pathWords11 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443799937825, 508224447265, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 443799937810, 508224447250, 0, 0, 0, 761192281410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818928035, 0, 0, 0,
  0, 371390558500, 435815067940, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 662249441125, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 591146403190, 662249441110, 0, 760807523414, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760807523415, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052625050, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27188110113, 31483077409, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18648507154, 23211909906, 27188110098, 31483077394, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45507494419, 0, 0, 0,
  0, 0, 23498207524, 27793174820, 0, 0, 0, 0, 47574517588, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 47550470213, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41391785814, 43774150486, 47574516822, 0, 0, 0, 0, 0,
  0, 0, 36946650199, 41390589287, 0, 47574516823, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774138249, 47565789065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551183002, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911830, 0, 2971961174, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2971948937
]⟩

private def group25_seed11 : TriangleEightLiftSeed :=
  {
    report := ⟨53085948363287, group25_pathWords11, 3, [5, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 19,
    validPaths := (show group25_pathWords11.checked 53085948363287 = true from checked_of_cells (cells := group25_pathCells11) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells12 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1384, none, some w22245, none, none, some w61, none, none,
  none, some w216, some w19, some w1383, none, some w22244, none, none, some w253, none, none, none,
  none, none, none, none, none, none, none, some w30, some w2324, none, none, none,
  none, some w221, none, some w8997, none, none, none, some w300, none, none, none, none,
  none, some w223, none, none, none, none, some w356, none, none, none, none, none,
  none, some w224, none, some w9025, none, some w22853, none, none, none, none, none, none,
  none, some w229, none, none, some w5742, none, none, none, none, none, none, none,
  none, some w230, none, none, none, none, none, none, none, none, none, none,
  none, some w238, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, some w20719, some w935, none, some w108, some w64, none,
  none, none, some w48, some w71, some w33, some w20718, some w947, none, some w371, some w270, some w21561, none,
  none, none, none, none, none, none, none, some w36, some w294, some w2938, none, none,
  none, none, some w637, some w8833, some w11958, none, none, none, some w7628, none, none, none,
  none, none, some w735, some w261, none, none, none, some w533, none, none, none, none,
  none, none, some w777, some w271, some w16334, some w10711, some w5709, none, none, none, none, none,
  none, none, some w791, some w278, none, some w5151, none, none, none, none, none, none,
  none, none, some w701, some w262, some w249, none, none, none, none, none, none, none,
  none, none, some w560, some w652, none, none, none, none, none, none, none, none,
  none, none, some w4917, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11827, some w3578, none, none, none, none, none, none, none,
  none, none, none, some w5928
]
private def group25_pathWords12 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508292641345, 0, 0, 728121033265, 0, 0,
  0, 251665994770, 298089816850, 371390558530, 0, 508292641090, 0, 0, 728121033010, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 761373624739, 0, 0, 0,
  0, 371390558740, 0, 508292641300, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 662265157750, 0, 761320347734, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 0, 760807523687, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27256304193, 31768290081, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27256303938, 31768290066, 0, 40926265650, 45507564562, 47585991218, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45507564563, 47551187363, 0, 0,
  0, 0, 23211909908, 27256304148, 31768290068, 0, 0, 0, 47550470228, 0, 0, 0,
  0, 0, 27793174853, 32373940549, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 41390725238, 43789867126, 47550470230, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 0, 47574517095, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565789338, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2736866697, 2972861833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2971949210
]⟩

private def group25_seed12 : TriangleEightLiftSeed :=
  {
    report := ⟨53085964616223, group25_pathWords12, 3, [8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords12.checked 53085964616223 = true from checked_of_cells (cells := group25_pathCells12) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells13 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1384, none, none, none, none, some w61, none, none,
  none, some w216, some w19, some w1383, none, none, none, none, some w253, some w22858, none, none,
  none, none, none, none, none, none, none, some w30, some w3125, none, none, none,
  none, some w221, none, none, none, none, none, some w300, none, none, none, none,
  none, some w223, some w8998, none, none, none, some w356, none, none, none, none, none,
  none, some w224, none, none, none, some w3940, none, none, none, none, none, none,
  none, some w229, some w9024, none, some w45156, none, none, none, none, none, none, none,
  none, some w230, none, none, none, none, none, none, none, none, none, none,
  none, some w238, some w220, none, none, none, none, none, none, none, none, none,
  none, some w4519, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, some w2010, some w20845, none, some w108, some w64, none,
  none, none, some w10559, some w1185, some w33, some w1963, some w20844, none, some w371, some w270, none, none,
  none, none, none, none, none, none, none, some w36, some w1137, some w21560, none, none,
  none, none, some w10582, some w257, some w8848, none, none, none, some w5152, none, none, none,
  none, none, some w11947, some w261, none, none, none, some w533, none, none, none, none,
  none, none, some w777, some w271, none, none, some w521, none, none, none, none, none,
  none, none, some w791, some w278, some w10710, some w2937, none, none, none, none, none, none,
  none, none, some w8879, some w262, some w249, none, none, none, none, none, none, none,
  none, none, some w9681, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w6720, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w15872, none, some w1755, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5386
]
private def group25_pathWords13 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 251665994770, 298089816850, 371390558530, 0, 0, 0, 0, 728121033010, 761373694514, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558740, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690800965, 509115310405, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 0, 0, 761320347766, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 662265157255, 0, 761320347751, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175105, 31819706945, 0, 40926265905, 45507564577, 0,
  0, 0, 15729054738, 18631729938, 23211909906, 27793174850, 31819706690, 0, 40926265650, 45507564562, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45506445843, 47585855907, 0, 0,
  0, 0, 23229772308, 27793175060, 31819706900, 0, 0, 0, 47574517332, 0, 0, 0,
  0, 0, 28078973253, 32373940549, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 43789866631, 47550470247, 0, 0, 0, 0, 0, 0,
  0, 0, 41391572328, 43789866616, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43789866633, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178906, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586920295, 0, 2972861799, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2971948681
]⟩

private def group25_seed13 : TriangleEightLiftSeed :=
  {
    report := ⟨53085998170655, group25_pathWords13, 3, [6, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords13.checked 53085998170655 = true from checked_of_cells (cells := group25_pathCells13) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells14 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w562, some w22260, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w3250, none, none,
  none, none, none, none, none, none, none, some w30, some w3125, none, none, none,
  none, some w45, none, none, none, none, some w494, some w300, none, none, none, none,
  none, some w40, some w1071, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, none, some w44883, none, none, none, none, none, none,
  none, some w43, some w1193, none, some w2275, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w4519, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, some w36079, some w706, none, some w108, some w435, none,
  none, none, some w48, some w1185, some w33, some w831, some w20846, none, none, some w438, none, none,
  none, none, none, none, none, none, none, some w36, some w1137, none, none, none,
  none, none, some w1305, some w57, some w1187, none, some w500, some w21426, some w5152, none, none, none,
  none, none, some w1407, some w54, none, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, some w1548, some w2937, none, none, none, none, none, none,
  none, none, some w1014, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1047, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w21477, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4874, some w33958, none, none, none, none, none, none, none,
  none, none, none, some w34073
]
private def group25_pathWords14 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192277314, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 728121028900, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 509115306565, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 760818674054, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249428615, 0, 760818674055, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 0, 40926265905, 45507564321, 0,
  0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714, 0, 0, 45507564306, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45506445843, 0, 0, 0,
  0, 0, 23229772068, 27793174820, 31819706660, 0, 40926261540, 45506441508, 47574517332, 0, 0, 0,
  0, 0, 28078969413, 32373936709, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774137991, 47550470247, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47550130330, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2737067657, 2971883145, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2973067418
]⟩

private def group25_seed14 : TriangleEightLiftSeed :=
  {
    report := ⟨53085998170903, group25_pathWords14, 3, [8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords14.checked 53085998170903 = true from checked_of_cells (cells := group25_pathCells14) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells15 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w41286, some w991, some w42066, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w3250, none, none,
  none, none, none, none, none, none, none, some w30, some w3125, none, none, none,
  none, some w45, none, some w42062, some w539, some w43789, none, some w45149, none, none, none, none,
  none, some w40, some w1071, none, none, none, some w1682, none, none, none, none, none,
  none, some w42, none, none, none, none, none, none, none, none, none, none,
  none, some w43, some w1193, none, none, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w4519, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, none, none, none, some w108, some w64, none,
  none, none, some w48, some w1185, some w33, none, none, none, none, none, some w39578, none,
  none, none, none, some w35406, some w848, some w36141, none, some w36, some w1137, some w39311, none, none,
  none, none, some w1305, some w57, some w1187, some w1097, some w910, some w38444, some w1783, none, none, none,
  none, none, some w1407, some w54, some w816, some w38036, none, some w533, none, none, none, none,
  none, none, some w101, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, some w1548, some w2937, none, none, none, none, none, none,
  none, none, some w1014, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1047, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w6720, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6602, none, none, none, none, none, some w4879, none, none,
  none, none, none, none, none, none, none, none, some w34054
]
private def group25_pathWords15 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 490790754865, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192277314, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558500, 0, 489956148820, 591146415700, 662249637460, 0, 761192277796, 0, 0, 0, 0,
  0, 444690797125, 509115306565, 0, 0, 0, 761192280645, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249428615, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18631729938, 23211909906, 0, 0, 0, 0, 0, 47574517362, 0,
  0, 0, 0, 22589901219, 27181681059, 30674422179, 0, 40926265875, 45506445843, 47554398627, 0, 0,
  0, 0, 23229772068, 27793174820, 31819706660, 36946736724, 41390601812, 43774346836, 47574517540, 0, 0, 0,
  0, 0, 28078969413, 32373936709, 36946650981, 41390602341, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774137991, 47550470247, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178906, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1451860772, 0, 0, 0, 0, 0, 2972874324, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2972874853
]⟩

private def group25_seed15 : TriangleEightLiftSeed :=
  {
    report := ⟨53085998236183, group25_pathWords15, 3, [3, 4, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords15.checked 53085998236183 = true from checked_of_cells (cells := group25_pathCells15) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells16 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w42067, some w558, some w43895, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w3250, none, none,
  none, none, none, none, none, none, none, some w30, some w3125, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, some w1071, none, none, some w44596, some w356, none, none, none, none, none,
  none, some w42, none, none, some w511, none, none, none, none, none, none, none,
  none, some w43, some w1193, some w44590, none, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w44889, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, none, none, none, some w811, some w64, none,
  none, none, some w48, some w1185, some w33, none, some w36147, some w673, some w38138, none, some w39486, none,
  none, none, none, none, none, none, none, some w36, some w1137, some w39244, none, none,
  none, none, some w1305, some w57, some w1187, none, none, some w38948, some w39202, none, none, none,
  none, none, some w1407, some w54, none, some w37754, some w590, some w533, none, none, none, none,
  none, none, some w101, some w55, some w557, some w842, some w521, none, none, none, none, none,
  none, none, some w105, some w37743, some w38942, some w2937, none, none, none, none, none, none,
  none, none, some w1014, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1047, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w1399, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4874, some w5386, none, none, none, none, none, none, none,
  none, none, none, some w34090
]
private def group25_pathWords16 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 496765391905, 591152960545, 662356513825, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192277314, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 509115306565, 0, 0, 728105161285, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 728117617750, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249428615, 728103133495, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818861882, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 0, 41397146657, 45507564577, 0,
  0, 0, 15729124674, 18631729938, 23211909906, 0, 31047836994, 36947060034, 41397282114, 0, 47571297602, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45506445843, 47551178867, 0, 0,
  0, 0, 23229772068, 27793174820, 31819706660, 0, 0, 45506572580, 47550269012, 0, 0, 0,
  0, 0, 28078969413, 32373936709, 0, 40910393925, 45507351109, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 40908366135, 45506445879, 47550470247, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178554, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2737067657, 2971948681, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2973198490
]⟩

private def group25_seed16 : TriangleEightLiftSeed :=
  {
    report := ⟨53085998301719, group25_pathWords16, 3, [8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords16.checked 53085998301719 = true from checked_of_cells (cells := group25_pathCells16) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells17 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w3250, none, none,
  none, none, none, none, none, none, none, some w30, some w3125, none, none, none,
  none, some w45, none, some w844, none, none, none, some w300, none, none, none, none,
  none, some w40, some w1071, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, some w949, none, none, none, none, none, none, none, none,
  none, some w43, some w9855, none, some w5742, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w4519, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, none, some w935, none, some w108, some w64, none,
  none, none, some w48, some w1185, some w33, none, some w947, none, none, none, some w3024, none,
  none, none, none, none, none, none, none, some w36, some w1137, some w2938, none, none,
  none, none, some w1305, some w1019, some w1187, none, none, none, some w5152, none, none, none,
  none, none, some w1407, some w54, none, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, some w1808, some w1340, some w5709, none, none, none, none, none,
  none, none, some w105, some w60, some w12022, some w5151, none, none, none, none, none, none,
  none, none, some w1014, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1047, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w4917, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2475, none, some w1755, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3578
]
private def group25_pathWords17 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192277314, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558500, 0, 508292641060, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 509115306565, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 662249429110, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249429095, 0, 760807523687, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31768290081, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066, 0, 0, 0, 47574517058, 0,
  0, 0, 0, 0, 0, 0, 0, 40926265875, 45506445843, 47551187363, 0, 0,
  0, 0, 23229772068, 27256303908, 31819706660, 0, 0, 0, 47574517332, 0, 0, 0,
  0, 0, 28078969413, 32373936709, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 47550470230, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774138471, 47574517095, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565789338, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586985831, 0, 2972861799, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2972861833
]⟩

private def group25_seed17 : TriangleEightLiftSeed :=
  {
    report := ⟨53086031725079, group25_pathWords17, 3, [6, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 14,
    validPaths := (show group25_pathWords17.checked 53086031725079 = true from checked_of_cells (cells := group25_pathCells17) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells18 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w22232, some w924, some w14235, some w61, none, none,
  none, none, some w19, none, none, none, none, some w14231, none, none, none, none,
  none, some w9811, none, none, some w14171, none, none, some w30, none, none, none, none,
  none, some w45, none, none, none, some w3628, some w14263, some w2482, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, none, some w45190, none, none, none, none, none, none,
  none, some w43, none, some w14267, some w1536, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w44256, some w220, none, none, none, none, none, none, none, none, none,
  none, some w45189, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w724, some w29, some w20684, some w1438, none, some w108, some w64, none,
  none, none, some w48, some w71, some w33, none, none, none, none, some w13866, none, none,
  none, none, some w441, some w11922, some w13706, some w36247, some w922, some w36, some w102, some w39625, none, none,
  none, none, some w95, some w57, none, none, some w13807, some w3601, some w2720, none, none, none,
  none, none, some w99, some w54, none, some w4071, some w13883, some w39628, none, none, none, none,
  none, none, some w101, some w55, none, some w13889, some w1667, none, none, none, none, none,
  none, none, some w105, some w60, some w13888, some w39627, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w39626, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w15824, none, none, none, some w34161, none, none, none, none,
  none, none, none, none, none, none, some w1755
]
private def group25_pathWords18 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 581519448625, 662268372865, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 662255920450, 0, 0, 0, 0,
  0, 298089261475, 0, 0, 508217624995, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 662265427540, 726438278740, 761058063956, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 762518381654, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 728017028455, 761191875943, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700490077225, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 762480771642, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27181427073, 31763634737, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 0, 0, 43780629826, 0, 0,
  0, 0, 18630611475, 23211354531, 27181287843, 31763634195, 36344965539, 40926265875, 45507564579, 47655048227, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 39243511380, 43790136916, 47556621908, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 41391589221, 45402392421, 47657398853, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 45501064278, 47574492246, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 45501007207, 47656879463, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47655048233, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2014520406, 0, 0, 0, 2978554966, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2972861799
]⟩

private def group25_seed18 : TriangleEightLiftSeed :=
  {
    report := ⟨53086470029847, group25_pathWords18, 3, [5, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 19,
    validPaths := (show group25_pathWords18.checked 53086470029847 = true from checked_of_cells (cells := group25_pathCells18) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells19 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w42301, some w924, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w3250, none, none,
  none, none, none, none, none, none, none, some w30, some w3125, none, none, none,
  none, some w45, none, none, none, none, some w645, some w2482, none, none, none, none,
  none, some w40, some w1071, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, none, none, none, none, none, none, none, none,
  none, some w43, some w1193, none, some w1536, none, none, none, none, none, none, none,
  none, some w46, none, some w45131, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w4519, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, none, some w1438, some w36834, some w108, some w64, none,
  none, none, some w48, some w1185, some w33, none, none, none, none, none, none, none,
  none, none, some w441, none, none, some w36437, some w922, some w36, some w1137, none, none, none,
  none, none, some w1305, some w57, some w1187, none, none, some w866, some w2720, none, none, none,
  none, none, some w1407, some w54, none, none, some w865, some w2637, none, none, none, none,
  none, none, some w101, some w55, none, none, some w1667, none, none, none, none, none,
  none, none, some w105, some w60, some w1548, some w2937, none, none, none, none, none, none,
  none, none, some w1014, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1047, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w6720, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4870, none, none, none, some w7047, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1755
]
private def group25_pathWords19 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192277314, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 700391650900, 761058063956, 0, 0, 0, 0,
  0, 444690797125, 509115306565, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249428615, 0, 761191875943, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 761191875944, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31763634737, 36058602033, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18631729938, 23211909906, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 18630611475, 0, 0, 32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0,
  0, 0, 23229772068, 27793174820, 31819706660, 0, 0, 43798525524, 47556621908, 0, 0, 0,
  0, 0, 28078969413, 32373936709, 0, 0, 43774478181, 47566128997, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 47574492246, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774137991, 47550470247, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178906, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371333, 0, 0, 0, 2973405765, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2972861799
]⟩

private def group25_seed19 : TriangleEightLiftSeed :=
  {
    report := ⟨53086535041559, group25_pathWords19, 3, [4, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords19.checked 53086535041559 = true from checked_of_cells (cells := group25_pathCells19) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells20 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w22276, some w538, none, some w61, none, none,
  none, none, some w19, none, none, some w22275, some w537, none, none, some w3250, none, none,
  none, none, none, none, none, none, none, some w30, some w3125, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, some w1071, none, none, some w1034, some w9049, none, none, none, none, none,
  none, some w42, none, none, none, none, none, none, none, none, none, none,
  none, some w43, some w1193, none, some w4106, none, none, none, none, none, none, none,
  none, some w46, none, some w44865, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w4519, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, none, some w710, some w20961, some w108, some w64, none,
  none, none, some w48, some w1185, some w33, none, some w709, some w20960, none, none, none, none,
  none, none, none, some w676, none, none, none, some w36, some w1137, none, none, none,
  none, none, some w1305, some w57, some w1187, none, none, none, some w5152, none, none, none,
  none, none, some w1407, some w54, none, none, some w1440, some w9711, none, none, none, none,
  none, none, some w101, some w55, none, some w1222, some w4705, none, none, none, none, none,
  none, none, some w105, some w60, some w21315, some w5982, none, none, none, none, none, none,
  none, none, some w1014, some w58, some w39561, none, none, none, none, none, none, none,
  none, none, some w1047, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w6720, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4870, none, none, none, some w9537, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1755
]
private def group25_pathWords20 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 517095400210, 581519909650, 0, 0, 761192277314, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 509115306565, 0, 0, 700386477925, 761052890981, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249428615, 0, 760807507303, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807507304, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31764095777, 36059063073, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18631729938, 23211909906, 0, 31764095762, 36059063058, 0, 0, 0, 0,
  0, 0, 0, 23211885075, 0, 0, 0, 40926265875, 45506445843, 0, 0, 0,
  0, 0, 23229772068, 27793174820, 31819706660, 0, 0, 0, 47574517332, 0, 0, 0,
  0, 0, 28078969413, 32373936709, 0, 0, 43793352549, 47551448933, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 43774154870, 47550469206, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774154855, 47574500711, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 43774137976, 47574500712, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178906, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371333, 0, 0, 0, 2971904325, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2972861799
]⟩

private def group25_seed20 : TriangleEightLiftSeed :=
  {
    report := ⟨53088145654295, group25_pathWords20, 3, [4, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords20.checked 53088145654295 = true from checked_of_cells (cells := group25_pathCells20) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells21 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w738, none, none, some w22342, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, some w552, some w912, none, some w22684, some w1669, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, some w1065, some w5743, none, none, none, none, none, none,
  none, some w43, none, none, some w45135, none, none, none, none, none, none, none,
  none, some w46, none, some w6023, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w20588, some w29, some w1719, some w20797, some w827, some w108, some w64, none,
  none, none, some w48, some w71, some w33, none, none, some w836, none, none, some w2061, none,
  none, none, some w20587, some w783, some w854, none, some w20975, some w36, some w102, some w2192, none, none,
  none, none, some w95, some w57, some w1060, some w1564, none, some w21339, some w39564, none, none, none,
  none, none, some w99, some w54, some w20973, none, some w21316, some w533, none, none, none, none,
  none, none, some w101, some w55, none, some w1638, some w39563, none, none, none, none, none,
  none, none, some w105, some w60, some w1428, some w7627, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, some w4482, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9519, none, none, some w15925, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1666
]
private def group25_pathWords21 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581469313585, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 517982987860, 581525188900, 0, 700388444500, 761192281636, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 700386220150, 761052633206, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 761192071783, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807511672, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681913905, 23211909921, 27792851505, 31713499697, 36345324321, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 36345324306, 0, 0, 47574517602, 0,
  0, 0, 18681913875, 22588918179, 27792851475, 0, 36341832099, 40926265875, 45507564579, 47553415587, 0, 0,
  0, 0, 23211909924, 27793174820, 31769375012, 36345324324, 0, 43795319124, 47574504996, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36341627541, 0, 43774277781, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 43793094774, 47574504486, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774138759, 47550469479, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565928602, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170772, 0, 0, 2971904340, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2971948664
]⟩

private def group25_seed21 : TriangleEightLiftSeed :=
  {
    report := ⟨53090226031127, group25_pathWords21, 3, [3, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 16,
    validPaths := (show group25_pathWords21.checked 53090226031127 = true from checked_of_cells (cells := group25_pathCells21) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells22 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w2952, none, none,
  none, none, none, none, none, none, none, some w30, some w2865, none, none, none,
  none, some w45, some w953, none, some w912, none, none, some w300, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, some w1050, none, some w1065, some w2652, none, none, none, none, none, none,
  none, some w43, none, none, none, none, none, none, none, none, none, none,
  none, some w46, none, some w6023, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w3372, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1236, some w1192, some w1086, some w29, some w934, none, some w827, some w108, some w64, none,
  none, none, some w48, some w1095, some w33, some w933, none, some w836, none, none, none, none,
  none, none, none, none, some w854, none, none, some w36, some w1063, none, none, none,
  none, none, some w1246, some w9604, some w1060, some w10628, none, none, some w4919, none, none, none,
  none, none, some w99, some w54, none, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, some w1408, some w1638, some w2638, none, none, none, none, none,
  none, none, some w899, some w60, some w1428, some w7627, none, none, none, none, none, none,
  none, none, some w923, some w58, some w39226, none, none, none, none, none, none, none,
  none, none, some w1048, some w2319, none, none, none, none, none, none, none, none,
  none, none, some w5711, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8766, none, some w33340, none, none, some w15925, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2626, none, none, some w20243, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5387
]
private def group25_pathWords22 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192281410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818928035, 0, 0, 0,
  0, 371390558500, 435815067940, 0, 581525188900, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 591146403190, 0, 700386220150, 760807524182, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807511672, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052625050, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36345324321, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0, 36345324306, 0, 0, 0, 0,
  0, 0, 0, 0, 27792851475, 0, 0, 40926265875, 45507494419, 0, 0, 0,
  0, 0, 23498207524, 27742843172, 31769375012, 36332777764, 0, 0, 47574517588, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41390589302, 43793094774, 47574517590, 0, 0, 0, 0, 0,
  0, 0, 36946650199, 41390589287, 43774138759, 47550469479, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589304, 43774137976, 47550469496, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774138249, 47565789065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551183002, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1704603940, 0, 2270798628, 0, 0, 2971904340, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309170262, 0, 0, 2971904342, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2972861816
]⟩

private def group25_seed22 : TriangleEightLiftSeed :=
  {
    report := ⟨53090226553367, group25_pathWords22, 3, [3, 5, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 26,
    validPaths := (show group25_pathWords22.checked 53090226553367 = true from checked_of_cells (cells := group25_pathCells22) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells23 : List (Option (WordWitness 11)) := [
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
  none, none, none, none, none, none, some w3742, some w20240, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7530
]
private def group25_pathWords23 : PathTable 11 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 2843944022, 2971896150, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2972861850
]⟩

private def group25_seed23 : TriangleEightLiftSeed :=
  {
    report := ⟨53090234417687, group25_pathWords23, 3, [5, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 16,
    validPaths := (show group25_pathWords23.checked 53090234417687 = true from checked_of_cells (cells := group25_pathCells23) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells24 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, some w14153, some w844, some w912, none, none, some w300, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, some w949, some w1065, some w44867, none, none, none, none, none, none,
  none, some w43, none, none, some w5742, none, none, none, none, none, none, none,
  none, some w46, none, some w6023, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, some w13718, some w935, some w827, some w108, some w64, none,
  none, none, some w48, some w71, some w33, some w13717, some w947, some w836, none, none, some w3024, none,
  none, none, none, none, some w854, none, none, some w36, some w102, some w2938, none, none,
  none, none, some w95, some w1019, some w1060, some w1564, none, none, some w7628, none, none, none,
  none, none, some w99, some w54, none, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, some w1808, some w1340, some w5709, none, none, none, none, none,
  none, none, some w105, some w60, some w1428, some w5151, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, some w4917, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1475, some w15888, some w13586, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2059, some w3578, none, none, none, none, none, none, none,
  none, none, none, some w7530
]
private def group25_pathWords24 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 444623106340, 508292641060, 581525188900, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 662249429110, 700386220150, 760807512182, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760807523687, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807511672, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27788944146, 31768290066, 36345324306, 0, 0, 47574517058, 0,
  0, 0, 0, 0, 27792851475, 0, 0, 40926265875, 45507564579, 47551187363, 0, 0,
  0, 0, 23211909924, 27256303908, 31769375012, 36345324324, 0, 0, 47550470228, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 47550470230, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774138759, 47574517095, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565789338, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911830, 2737068150, 2973407318, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2735883657, 2972861833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2972861850
]⟩

private def group25_seed24 : TriangleEightLiftSeed :=
  {
    report := ⟨53090259583511, group25_pathWords24, 3, [5, 8, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 32,
    validPaths := (show group25_pathWords24.checked 53090259583511 = true from checked_of_cells (cells := group25_pathCells24) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells25 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1384, none, none, none, none, some w61, none, none,
  none, some w216, some w19, some w1383, none, none, none, none, some w253, none, none, none,
  none, none, none, none, none, none, none, some w30, some w2324, none, none, none,
  none, some w221, none, none, none, none, none, some w300, none, none, none, none,
  none, some w223, none, some w9832, none, none, some w356, none, none, none, none, none,
  none, some w224, none, none, none, some w3940, none, none, none, none, none, none,
  none, some w229, none, some w9867, some w6362, none, none, none, none, none, none, none,
  none, some w230, none, some w45155, none, none, none, none, none, none, none, none,
  none, some w238, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, some w2010, some w1720, some w37020, some w108, some w64, none,
  none, none, some w48, some w71, some w33, some w1963, some w9623, some w37018, some w371, some w270, some w39590, none,
  none, none, none, none, none, some w826, none, some w36, some w294, some w3774, none, none,
  none, none, some w637, some w257, none, some w9633, none, none, some w10730, none, none, none,
  none, none, some w735, some w9616, some w16259, none, none, some w533, none, none, none, none,
  none, none, some w777, some w271, none, none, some w521, none, none, none, none, none,
  none, none, some w791, some w278, some w16362, some w39583, none, none, none, none, none, none,
  none, none, some w701, some w262, some w249, none, none, none, none, none, none, none,
  none, none, some w560, some w652, none, none, none, none, none, none, none, none,
  none, none, some w4078, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4872, some w1755, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5639
]
private def group25_pathWords25 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 251665994770, 298089816850, 371390558530, 0, 0, 0, 0, 728121033010, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 761373624739, 0, 0, 0,
  0, 371390558740, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690800965, 0, 581592883525, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 0, 0, 761320347766, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 700637866375, 761052621191, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 761320347256, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32369885745, 36349555265, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32369885490, 36349555010, 40926265650, 45507564562, 47585860146, 0,
  0, 0, 0, 0, 0, 32369885715, 0, 40926265875, 45507564563, 47551179171, 0, 0,
  0, 0, 23211909908, 27793175060, 0, 36349555220, 0, 0, 47550469716, 0, 0, 0,
  0, 0, 27793174853, 31837069637, 36349555013, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373937238, 36946711638, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 43776305543, 47582521703, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565788826, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2736866663, 2972861799, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2971948698
]⟩

private def group25_seed25 : TriangleEightLiftSeed :=
  {
    report := ⟨53094520996383, group25_pathWords25, 3, [6, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 14,
    validPaths := (show group25_pathWords25.checked 53094520996383 = true from checked_of_cells (cells := group25_pathCells25) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells26 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w3250, none, none,
  none, none, none, none, none, none, none, some w30, some w3125, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, some w8999, some w819, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, none, none, none, none, none, none, none, none,
  none, some w43, some w1193, some w984, some w6362, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w4519, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, none, some w1720, none, some w108, some w64, none,
  none, none, some w48, some w1185, some w33, none, none, none, none, none, some w3476, none,
  none, none, none, none, none, some w826, none, some w36, some w1137, some w3774, none, none,
  none, none, some w1305, some w57, some w8854, some w1061, none, none, some w5152, none, none, none,
  none, none, some w1407, some w1056, some w11968, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, some w1548, some w2937, none, none, none, none, none, none,
  none, none, some w1014, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1047, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w4078, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11801, none, none, none, some w9544, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1755
]
private def group25_pathWords26 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192277314, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 517168370245, 581592879685, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249428615, 700386208135, 761052621191, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32369885745, 0, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18631729938, 23211909906, 0, 0, 0, 0, 0, 47574508866, 0,
  0, 0, 0, 0, 0, 32369885715, 0, 40926265875, 45506445843, 47551179171, 0, 0,
  0, 0, 23229772068, 27793174820, 32323023140, 36349554980, 0, 0, 47574517332, 0, 0, 0,
  0, 0, 28078969413, 31837065797, 36132033093, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774137991, 47550470247, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565788826, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1989816901, 0, 0, 0, 2973407333, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2972861799
]⟩

private def group25_seed26 : TriangleEightLiftSeed :=
  {
    report := ⟨53094588105239, group25_pathWords26, 3, [4, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 14,
    validPaths := (show group25_pathWords26.checked 53094588105239 = true from checked_of_cells (cells := group25_pathCells26) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells27 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, some w912, none, none, some w300, none, none, none, none,
  none, some w40, none, some w819, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, some w1065, some w5743, none, none, none, none, none, none,
  none, some w43, none, some w984, some w6362, none, none, none, none, none, none, none,
  none, some w46, some w16883, some w6023, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, some w1719, some w1720, some w827, some w108, some w64, none,
  none, none, some w48, some w71, some w33, none, none, some w836, none, none, some w3476, none,
  none, none, none, none, some w854, some w826, some w13780, some w36, some w102, some w3774, none, none,
  none, none, some w95, some w57, some w1060, some w1061, none, none, some w10730, none, none, none,
  none, none, some w99, some w1056, some w1426, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, none, some w1638, some w10735, none, none, none, none, none,
  none, none, some w105, some w60, some w16355, some w7627, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, some w4078, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3891, none, none, some w11809, none, none, some w10526, none, none,
  none, none, none, none, none, some w2474, none, none, some w13559, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1666
]
private def group25_pathWords27 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 581525188900, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 581592879685, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 700386220150, 761052633206, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 700386208135, 761052621191, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 700386219640, 760807511672, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27792851505, 32369885745, 36345324321, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 36345324306, 0, 0, 47574508866, 0,
  0, 0, 0, 0, 27792851475, 32369885715, 36349231635, 40926265875, 45507564579, 47551179171, 0, 0,
  0, 0, 23211909924, 27793174820, 31769375012, 36349554980, 0, 0, 47550469716, 0, 0, 0,
  0, 0, 27793175109, 31837065797, 36349555269, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 43793094774, 47551191158, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774138727, 47550469479, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565788826, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1452945700, 0, 0, 2271847204, 0, 0, 2973406804, 0, 0,
  0, 0, 0, 0, 0, 2309165637, 0, 0, 2971904357, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2971948664
]⟩

private def group25_seed27 : TriangleEightLiftSeed :=
  {
    report := ⟨53098815963671, group25_pathWords27, 3, [3, 4, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 32,
    validPaths := (show group25_pathWords27.checked 53098815963671 = true from checked_of_cells (cells := group25_pathCells27) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells28 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1384, none, none, none, none, some w61, none, none,
  none, some w216, some w19, some w1383, none, none, none, none, some w253, some w22857, none, none,
  none, none, none, none, none, none, none, some w30, some w2378, none, none, none,
  none, some w221, none, none, none, none, none, some w300, none, none, none, none,
  none, some w223, none, none, none, none, some w356, none, none, none, none, none,
  none, some w224, some w6008, none, none, some w3940, none, none, none, none, none, none,
  none, some w229, none, none, none, none, none, none, none, none, none, none,
  none, some w230, some w5458, some w4295, none, none, none, none, none, none, none, none,
  none, some w238, some w220, none, none, none, none, none, none, none, none, none,
  none, some w2581, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1031, some w1018, some w878, some w29, some w2010, none, some w1807, some w108, some w64, none,
  none, none, some w6248, some w877, some w33, some w1963, none, some w8861, some w371, some w270, none, none,
  none, none, none, none, none, none, some w855, some w36, some w889, some w39589, none, none,
  none, none, some w5944, some w257, none, none, none, none, some w3231, none, none, none,
  none, none, some w6258, some w261, some w6268, none, none, some w533, none, none, none, none,
  none, none, some w6657, some w271, none, none, some w521, none, none, none, none, none,
  none, none, some w791, some w278, none, some w4079, none, none, none, none, none, none,
  none, none, some w701, some w262, some w249, none, none, none, none, none, none, none,
  none, none, some w5697, some w2102, none, none, none, none, none, none, none, none,
  none, none, some w5981, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w15848, none, none, some w3743, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1666
]
private def group25_pathWords28 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 251665994770, 298089816850, 371390558530, 0, 0, 0, 0, 728121033010, 761373628978, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818858403, 0, 0, 0,
  0, 371390558740, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517983048790, 582407558230, 0, 0, 761320347766, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 700637865880, 761052620696, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620698, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175105, 0, 36899734065, 40926265905, 45507564577, 0,
  0, 0, 15728006162, 18630681362, 23211909906, 27793174850, 0, 36899733810, 40926265650, 45507564562, 0, 0,
  0, 0, 0, 0, 0, 0, 36899734035, 40926265875, 45489668627, 47585851811, 0, 0,
  0, 0, 23212995092, 27793175060, 0, 0, 0, 0, 47574513236, 0, 0, 0,
  0, 0, 27810537797, 32373940549, 36400472389, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32651744342, 36946711638, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 0, 47582521735, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43789866617, 47565788793, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178650, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309166166, 0, 0, 2973407350, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2971948664
]⟩

private def group25_seed28 : TriangleEightLiftSeed :=
  {
    report := ⟨53103110930975, group25_pathWords28, 3, [5, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords28.checked 53103110930975 = true from checked_of_cells (cells := group25_pathCells28) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells29 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w682, none, none, none, some w61, none, none,
  none, none, some w19, none, some w681, none, none, none, none, some w2276, none, none,
  none, none, none, none, none, none, none, some w30, some w2378, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, some w1020, none, none, some w3249, none, none, none, none, none,
  none, some w42, some w901, none, none, some w3500, none, none, none, none, none, none,
  none, some w43, none, none, none, none, none, none, none, none, none, none,
  none, some w46, some w1099, some w4295, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w2581, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1031, some w1018, some w878, some w815, some w13708, none, some w1807, some w108, some w64, none,
  none, none, some w48, some w877, some w830, some w13707, none, none, none, none, some w3477, none,
  none, none, none, none, none, none, some w855, some w36, some w889, some w3022, none, none,
  none, none, some w1032, some w57, none, none, none, none, some w3231, none, none, none,
  none, none, some w1104, some w54, some w1088, some w1427, none, some w3232, none, none, none, none,
  none, none, some w1221, some w55, none, none, some w39570, none, none, none, none, none,
  none, none, some w105, some w60, none, none, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w864, some w2102, none, none, none, none, none, none, none, none,
  none, none, some w5981, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9512, none, some w2474, none, none, some w34140, none, none, none,
  none, none, none, none, some w2626, none, none, some w3743, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1666
]
private def group25_pathWords29 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 434991899410, 0, 0, 0, 0, 761192211778, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818858403, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 591146403685, 0, 0, 760807524165, 0, 0, 0, 0, 0,
  0, 517982987350, 582407496790, 0, 0, 761192281174, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 700386207640, 761052620696, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620698, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734065, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0, 0, 0, 0, 47574517570, 0,
  0, 0, 0, 0, 0, 0, 36899734035, 40926265875, 45489668627, 47551318435, 0, 0,
  0, 0, 23212994852, 27793174820, 0, 0, 0, 0, 47574513236, 0, 0, 0,
  0, 0, 27810533957, 32373936709, 36400468549, 41390589797, 0, 47574517573, 0, 0, 0, 0,
  0, 0, 32651682902, 36946650198, 0, 0, 47574512726, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137977, 47565788793, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178650, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1738158661, 0, 2309165637, 0, 0, 2973407045, 0, 0, 0,
  0, 0, 0, 0, 2309170262, 0, 0, 2973407350, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2971948664
]⟩

private def group25_seed29 : TriangleEightLiftSeed :=
  {
    report := ⟨53103111193111, group25_pathWords29, 3, [4, 5, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords29.checked 53103111193111 = true from checked_of_cells (cells := group25_pathCells29) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells30 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w2276, none, none,
  none, none, none, none, none, none, none, some w30, some w2378, none, none, none,
  none, some w45, none, none, some w912, none, none, some w300, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, some w901, none, some w1065, some w5743, none, none, none, none, none, none,
  none, some w43, none, none, none, none, none, none, none, none, none, none,
  none, some w46, some w1099, some w6023, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w2581, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1031, some w1018, some w878, some w29, some w1719, none, some w827, some w108, some w64, none,
  none, none, some w48, some w877, some w33, none, none, some w836, none, none, none, none,
  none, none, none, none, some w854, none, some w855, some w36, some w889, none, none, none,
  none, none, some w1032, some w57, some w1060, some w1564, none, none, some w3231, none, none, none,
  none, none, some w1104, some w54, some w1088, none, none, some w533, none, none, none, none,
  none, none, some w1221, some w55, none, some w1638, some w10735, none, none, none, none, none,
  none, none, some w105, some w60, some w1428, some w7627, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w864, some w2102, none, none, none, none, none, none, none, none,
  none, none, some w5981, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2626, none, some w33680, some w20243, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1082, some w1666, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7530
]
private def group25_pathWords30 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192211778, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 728121033235, 760818858403, 0, 0, 0,
  0, 371390558500, 0, 0, 581525188900, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 582407496790, 0, 700386220150, 761052633206, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 700386207640, 760807511672, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620698, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851505, 0, 36345324321, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630681362, 23211909906, 0, 0, 36345324306, 0, 0, 0, 0,
  0, 0, 0, 0, 27792851475, 0, 36899734035, 40926265875, 45489668627, 0, 0, 0,
  0, 0, 23212994852, 27793174820, 31769375012, 36345324324, 0, 0, 47574513236, 0, 0, 0,
  0, 0, 27810533957, 32373936709, 36400468549, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32651682902, 36946650198, 0, 43793094774, 47551191158, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774138759, 47550469479, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137977, 47565788793, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178650, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309170262, 0, 2737068406, 2971904342, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2737067640, 2971948664, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2972861850
]⟩

private def group25_seed30 : TriangleEightLiftSeed :=
  {
    report := ⟨53107405898263, group25_pathWords30, 3, [5, 7, 9, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 26,
    validPaths := (show group25_pathWords30.checked 53107405898263 = true from checked_of_cells (cells := group25_pathCells30) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells31 : List (Option (WordWitness 11)) := [
  none, some w304, some w346, some w20, some w41445, none, none, none, some w688, some w164, none, none,
  none, some w216, some w19, some w8287, none, none, none, some w1342, some w163, some w16973, none, none,
  none, some w190, some w41444, none, none, none, some w1341, some w305, some w2324, none, none, none,
  none, some w221, none, none, none, none, none, some w1567, none, none, none, none,
  none, some w223, none, none, none, none, some w1864, none, none, none, none, none,
  none, some w224, none, none, none, some w45158, none, none, none, none, none, none,
  none, some w229, none, none, none, none, none, none, none, none, none, none,
  none, some w230, none, some w1722, none, none, none, none, none, none, none, none,
  none, some w238, some w1862, none, none, none, none, none, none, none, none, none,
  none, some w2199, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1085, some w370, some w442, some w29, some w35935, none, some w863, some w171, some w651, none,
  none, none, some w420, some w71, some w33, some w10594, none, some w1861, some w177, some w270, none, none,
  none, none, some w307, some w217, some w35932, none, some w1860, some w434, some w294, none, none, none,
  none, none, some w1263, some w257, none, none, none, none, none, none, none, none,
  none, none, some w1337, some w261, none, none, none, some w1534, none, none, none, none,
  none, none, some w1398, some w271, none, none, some w1890, none, none, none, none, none,
  none, none, some w1338, some w278, none, some w1736, none, none, none, none, none, none,
  none, none, some w1266, some w262, some w1782, none, none, none, none, none, none, none,
  none, none, some w1339, some w2478, none, none, none, none, none, none, none, none,
  none, none, some w3915, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1700, none, some w3015, none, none, none, none, none, none,
  none, none, none, none, some w7048
]
private def group25_pathWords31 : PathTable 11 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 0, 0, 654820260385, 728121033505, 0, 0,
  0, 251665994770, 298089816850, 371390559250, 0, 0, 0, 654820250530, 728121033490, 761373624738, 0, 0,
  0, 298089816595, 371390554435, 0, 0, 0, 654820250275, 728121032995, 761373624739, 0, 0, 0,
  0, 371390558740, 0, 0, 0, 0, 0, 760923846228, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 0, 0, 761059182437, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 0, 0, 761336076406, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 760917284472, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 760800962441, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761087293594, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27793171265, 0, 36344969761, 40926266145, 45507564593, 0,
  0, 0, 14049315234, 18630613554, 23211909906, 27793175570, 0, 36344959906, 40926266130, 45507564562, 0, 0,
  0, 0, 18630613539, 23211909651, 27793170755, 0, 36344959651, 40926265635, 45507564563, 0, 0, 0,
  0, 0, 23211909652, 27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 27793170757, 32373940549, 0, 0, 0, 47557740389, 0, 0, 0, 0,
  0, 0, 32373871702, 36946711638, 0, 0, 47566198902, 0, 0, 0, 0, 0,
  0, 0, 36945610087, 41391572327, 0, 47557330279, 0, 0, 0, 0, 0, 0,
  0, 0, 41373947512, 43789866616, 47550060152, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43507869577, 47567955849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47585851546, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2587121272, 0, 2972997240, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2974115721
]⟩

private def group25_seed31 : TriangleEightLiftSeed :=
  {
    report := ⟨53223370015279, group25_pathWords31, 3, [7, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords31.checked 53223370015279 = true from checked_of_cells (cells := group25_pathCells31) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells32 : List (Option (WordWitness 11)) := [
  none, some w304, some w346, some w20, none, some w14156, none, none, some w688, some w164, none, none,
  none, none, some w19, none, some w14158, none, none, none, some w163, some w5187, none, none,
  none, some w190, none, some w10887, none, none, none, none, some w22862, none, none, none,
  none, some w334, some w2235, none, none, some w14219, some w9875, some w45182, none, none, none, none,
  none, some w323, none, none, none, none, some w1864, none, none, none, none, none,
  none, some w327, none, none, none, some w22861, none, none, none, none, none, none,
  none, some w332, none, none, some w45177, none, none, none, none, none, none, none,
  none, some w335, none, some w1722, none, none, none, none, none, none, none, none,
  none, some w341, some w1862, none, none, none, none, none, none, none, none, none,
  none, some w2199, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2629, some w10556, some w442, some w29, some w20753, some w13748, some w863, some w171, some w651, none,
  none, none, some w1883, some w71, some w33, none, some w13751, none, some w177, some w3229, some w21565, none,
  none, none, some w307, some w217, none, some w10619, none, some w13823, some w3473, some w8924, none, none,
  none, none, some w536, some w393, some w2717, some w20982, some w9656, some w10722, none, none, none, none,
  none, none, some w1806, some w394, none, none, none, some w1534, none, none, none, none,
  none, none, some w2158, some w412, none, none, some w1890, none, none, none, none, none,
  none, none, some w2159, some w391, none, some w1736, none, none, none, none, none, none,
  none, none, some w2190, some w361, some w1782, none, none, none, none, none, none, none,
  none, none, some w2191, some w2478, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3334, some w8103, none, none, none, none, none, none, none,
  none, none, none, some w20044
]
private def group25_pathWords32 : PathTable 11 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 0, 0, 654820260385, 728121033505, 0, 0,
  0, 0, 298089816850, 0, 444690810130, 0, 0, 0, 728121033490, 761659955762, 0, 0,
  0, 298089816595, 0, 444690732355, 0, 0, 0, 0, 761659955747, 0, 0, 0,
  0, 371390554420, 444690800980, 0, 0, 654820059700, 728121020980, 761659955764, 0, 0, 0, 0,
  0, 444690731845, 0, 0, 0, 0, 761059182437, 0, 0, 0, 0, 0,
  0, 517981942870, 0, 0, 0, 761622337654, 0, 0, 0, 0, 0, 0,
  0, 591129691495, 0, 0, 761621817735, 0, 0, 0, 0, 0, 0, 0,
  0, 661982041720, 0, 760917284472, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 696108017545, 760800962441, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761087293594, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13599536721, 18630613537, 23211909921, 27793175633, 32373879889, 36344969761, 40926266145, 45507564593, 0,
  0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714, 0, 40926266130, 45507563826, 47603747234, 0,
  0, 0, 18630613539, 23211909651, 0, 32373871939, 0, 40926253731, 45507563811, 47603747235, 0, 0,
  0, 0, 23211909684, 27793170740, 32373940564, 36344769076, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 0, 27793175061, 32373871429, 0, 0, 0, 47557740389, 0, 0, 0, 0,
  0, 0, 32373940566, 36945605718, 0, 0, 47566198902, 0, 0, 0, 0, 0,
  0, 0, 36946711911, 41373877607, 0, 47557330279, 0, 0, 0, 0, 0, 0,
  0, 0, 41391576696, 43506751096, 47550060152, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43789936521, 47567955849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1450744372, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1737073173
]⟩

private def group25_seed32 : TriangleEightLiftSeed :=
  {
    report := ⟨53223370015335, group25_pathWords32, 3, [3, 4, 5]⟩,
    ears := ⟨#[]⟩,
    edges := 18,
    validPaths := (show group25_pathWords32.checked 53223370015335 = true from checked_of_cells (cells := group25_pathCells32) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells33 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1668, some w41906, none, none, some w869, some w61, none, none,
  none, none, some w19, none, none, none, none, some w868, none, some w1941, none, none,
  none, some w41234, some w1126, some w41905, none, none, none, some w30, some w1965, none, none, none,
  none, some w45, some w543, none, none, some w43502, none, some w300, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, none, some w8339, none, none, none, none, none, none,
  none, some w43, none, none, some w45033, none, none, none, none, none, none, none,
  none, some w46, none, some w45111, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w2793, none, none, none, none, none, none, none, none, none, none,
  none, none, some w747, some w742, some w35353, some w29, some w35942, some w36558, some w880, some w108, some w64, none,
  none, none, some w48, some w71, some w33, none, none, some w879, some w2136, none, none, none,
  none, none, some w35354, some w1886, some w1264, some w36557, none, some w36, some w674, none, none, none,
  none, none, some w95, some w57, some w941, some w36937, some w37835, none, none, none, none, none,
  none, none, some w492, some w54, none, none, none, some w533, none, none, none, none,
  none, none, some w556, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w605, some w60, none, some w39524, none, none, none, none, none, none,
  none, none, some w640, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w677, some w2193, none, none, none, none, none, none, none, none,
  none, none, some w5149, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5384, none, some w4877, none, none, none, none, none, none,
  none, none, none, none, some w7046
]
private def group25_pathWords33 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 0, 0, 654820287265, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 761192281682, 0, 0,
  0, 320385470995, 371390562835, 444690878995, 0, 0, 0, 728121033235, 760836753827, 0, 0, 0,
  0, 371390558500, 444690797140, 0, 0, 654820119460, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 761052960886, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 761053620615, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 761186637432, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761053739162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 20024091937, 23211909921, 27793179937, 32374018609, 36344996641, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 36344996626, 40926267954, 0, 0, 0,
  0, 0, 20024091939, 23211910179, 27793179155, 32374018579, 0, 40926265875, 45507564051, 0, 0, 0,
  0, 0, 23211909924, 27793174820, 32373936724, 36344828836, 40926258084, 0, 0, 0, 0, 0,
  0, 0, 27793174821, 32373936709, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373936726, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946650471, 41390589287, 0, 47574164839, 0, 0, 0, 0, 0, 0,
  0, 0, 41390593656, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774207881, 47565858697, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47552297114, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2586990200, 0, 2972866168, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2972018569
]⟩

private def group25_seed33 : TriangleEightLiftSeed :=
  {
    report := ⟨53635686875799, group25_pathWords33, 3, [7, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords33.checked 53635686875799 = true from checked_of_cells (cells := group25_pathCells33) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells34 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1668, none, some w42428, none, some w869, some w61, none, none,
  none, none, some w19, none, none, none, none, some w868, none, none, none, none,
  none, none, some w1126, none, some w42427, none, none, some w30, none, none, none, none,
  none, some w45, none, some w552, none, none, none, some w1669, none, none, none, none,
  none, some w40, none, none, some w43477, none, some w44948, none, none, none, none, none,
  none, some w42, none, none, none, some w8339, none, none, none, none, none, none,
  none, some w43, none, none, some w44946, none, none, none, none, none, none, none,
  none, some w46, none, some w2274, none, none, none, none, none, none, none, none,
  none, some w49, some w45112, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w35348, some w29, some w2631, some w36561, some w880, some w108, some w64, none,
  none, none, some w48, some w71, some w33, none, none, some w879, some w2136, none, some w2061, none,
  none, none, some w35347, some w1886, some w1264, some w36562, some w37361, some w36, some w102, some w2192, none, none,
  none, none, some w95, some w57, some w1040, some w748, some w37811, none, some w39301, none, none, none,
  none, none, some w99, some w54, some w36901, some w37818, none, some w533, none, none, none, none,
  none, none, some w101, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, none, some w2318, none, none, none, none, none, none,
  none, none, some w106, some w58, some w39525, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, some w4482, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2709, none, some w1666, none, none, none, none, none, none,
  none, none, none, none, some w4878
]
private def group25_pathWords34 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517984313905, 0, 654820287265, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0,
  0, 0, 371390562835, 0, 517984313875, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 517982987860, 0, 0, 0, 761192281636, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 654816918085, 0, 760854649413, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 761052960886, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760852294023, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807183992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761186641801, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091185, 23211909921, 27793179185, 32374019617, 36344996641, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 0, 36344996626, 40926267954, 0, 47574517602, 0,
  0, 0, 20024091155, 23211910179, 27793179155, 32374019619, 36947976723, 40926265875, 45507564579, 47553415587, 0, 0,
  0, 0, 23211909924, 27793174820, 32373941844, 36946650708, 40926057380, 0, 47553415588, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36341627461, 40926067269, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 47550448999, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47574165112, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565928602, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2586912376, 0, 2971948664, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2972870537
]⟩

private def group25_seed34 : TriangleEightLiftSeed :=
  {
    report := ⟨53635686877719, group25_pathWords34, 3, [7, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group25_pathWords34.checked 53635686877719 = true from checked_of_cells (cells := group25_pathCells34) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells35 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1668, none, some w22238, none, some w22629, some w61, none, none,
  none, none, some w19, none, none, some w22237, none, some w22628, none, none, none, none,
  none, none, some w1126, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, none, some w22627, none, some w22803, none, none, none, none, none,
  none, some w42, none, none, none, some w22783, none, none, none, none, none, none,
  none, some w43, none, some w508, some w22840, none, none, none, none, none, none, none,
  none, some w46, none, some w2274, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1429, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, some w20705, some w20817, some w880, some w108, some w21366, none,
  none, none, some w48, some w71, some w33, some w20704, some w20818, some w879, some w21265, some w21365, some w1459, none,
  none, none, none, some w1886, some w1264, none, none, some w36, some w102, some w1400, none, none,
  none, none, some w95, some w57, none, none, none, none, some w1915, none, none, none,
  none, none, some w99, some w54, none, some w21262, some w21364, some w21482, none, none, none, none,
  none, none, some w101, some w55, some w21261, some w589, some w21544, none, none, none, none, none,
  none, none, some w105, some w551, some w849, some w2318, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, some w21542, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4045, none, none, none, some w6241, none, none, none, none,
  none, none, none, none, none, none, some w1755
]
private def group25_pathWords35 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226536225, 0, 662589375265, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 508226536210, 0, 662589375250, 0, 0, 0, 0,
  0, 0, 371390562835, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 662533539685, 0, 760823908197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 760805434454, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 728048485735, 761158845799, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807183992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858042, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27190199073, 31764158513, 36344996641, 40926265905, 44114084641, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27190199058, 31764158514, 36344996626, 41411835954, 44114084626, 47572280642, 0,
  0, 0, 0, 23211910179, 27793179155, 0, 0, 40926265875, 45507564579, 47551178627, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 0, 0, 47550330452, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 41408497509, 44058249061, 47550339653, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41408346230, 45503030358, 47572427862, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 40853718375, 45503104359, 47550448999, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47572280650, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2016486486, 0, 0, 0, 2971903062, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2972861799
]⟩

private def group25_seed35 : TriangleEightLiftSeed :=
  {
    report := ⟨53635695264279, group25_pathWords35, 3, [5, 6, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 15,
    validPaths := (show group25_pathWords35.checked 53635695264279 = true from checked_of_cells (cells := group25_pathCells35) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells36 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1668, none, some w42169, none, some w869, some w61, none, none,
  none, none, some w19, none, none, none, none, some w868, none, none, none, none,
  none, none, some w1126, none, some w42168, none, none, some w30, none, none, none, none,
  none, some w45, none, some w844, none, none, none, some w300, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, some w949, none, some w45029, none, none, none, none, none, none,
  none, some w43, none, none, some w5742, none, none, none, none, none, none, none,
  none, some w46, none, some w2274, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, some w35894, some w935, some w880, some w108, some w64, none,
  none, none, some w48, some w71, some w33, some w35893, some w947, some w879, some w2136, none, some w3024, none,
  none, none, none, some w1886, some w35776, some w36290, none, some w36, some w102, some w2938, none, none,
  none, none, some w95, some w1019, some w1306, none, none, none, some w7628, none, none, none,
  none, none, some w99, some w54, none, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, some w1808, some w1340, some w5709, none, none, none, none, none,
  none, none, some w105, some w60, none, some w2318, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w39213, none, none, none, none, none, none, none, none,
  none, none, some w4917, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1475, none, some w6241, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3578
]
private def group25_pathWords36 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508292645425, 0, 654820287265, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 0, 0, 0,
  0, 0, 371390562835, 0, 508292645395, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 508292641060, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 662249429110, 0, 761052960854, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760807523687, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807183992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27788616481, 31768290081, 36344996641, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27788616466, 31768290066, 36344996626, 40926267954, 0, 47574517058, 0,
  0, 0, 0, 23211910179, 27256308243, 31768290339, 0, 40926265875, 45507564579, 47551187363, 0, 0,
  0, 0, 23211909924, 27256303908, 31768290084, 0, 0, 0, 47550470228, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 47550470230, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 47550448999, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47550449033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565789338, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911830, 0, 2971903062, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2972861833
]⟩

private def group25_seed36 : TriangleEightLiftSeed :=
  {
    report := ⟨53635720430103, group25_pathWords36, 3, [5, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group25_pathWords36.checked 53635720430103 = true from checked_of_cells (cells := group25_pathCells36) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells37 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1668, none, none, none, some w869, some w61, none, none,
  none, none, some w19, none, none, none, none, some w868, none, some w3250, none, none,
  none, none, some w1126, none, none, none, none, some w30, some w3125, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, some w1071, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, none, some w8339, none, none, none, none, none, none,
  none, some w43, some w1193, none, some w45030, none, none, none, none, none, none, none,
  none, some w46, none, some w2274, none, none, none, none, none, none, none, none,
  none, some w49, some w44859, none, none, none, none, none, none, none, none, none,
  none, some w4519, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, some w2631, some w36440, some w880, some w37746, some w64, none,
  none, none, some w48, some w1185, some w33, none, some w36439, some w879, some w37745, none, none, none,
  none, none, none, some w35536, some w1264, some w36348, none, some w36, some w1137, none, none, none,
  none, none, some w1305, some w57, some w1187, none, none, none, some w5152, none, none, none,
  none, none, some w1407, some w54, none, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, some w1548, some w2318, none, none, none, none, none, none,
  none, none, some w1014, some w58, some w39210, none, none, none, none, none, none, none,
  none, none, some w1047, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w6720, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2475, none, some w1755, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5386
]
private def group25_pathWords37 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 0, 0, 654820287265, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 654820287250, 0, 761192277314, 0, 0,
  0, 0, 371390562835, 0, 0, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 509115306565, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 761052960886, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249428615, 0, 761052960871, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807183992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 760807184009, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793179185, 32318464801, 36344996641, 40908399393, 45507564577, 0,
  0, 0, 15729124674, 18631729938, 23211909906, 0, 32318464786, 36344996626, 40908399378, 0, 0, 0,
  0, 0, 0, 23229776403, 27793179155, 31819710995, 0, 40926265875, 45506445843, 0, 0, 0,
  0, 0, 23229772068, 27793174820, 31819706660, 0, 0, 0, 47574517332, 0, 0, 0,
  0, 0, 28078969413, 32373936709, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774137991, 47550448999, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 43774137976, 47550449000, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178906, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586985831, 0, 2972861799, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2971948681
]⟩

private def group25_seed37 : TriangleEightLiftSeed :=
  {
    report := ⟨53635753984535, group25_pathWords37, 3, [6, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group25_pathWords37.checked 53635753984535 = true from checked_of_cells (cells := group25_pathCells37) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells38 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w41439, none, none, some w22357, some w869, some w44425, none, none,
  none, none, some w19, none, none, none, some w22356, some w868, some w44424, some w1294, none, none,
  none, none, some w1126, none, none, none, none, some w30, some w1267, none, none, none,
  none, some w45, none, none, none, none, none, some w1462, none, none, none, none,
  none, some w40, none, none, none, some w44421, some w356, none, none, none, none, none,
  none, some w42, none, none, none, some w44928, none, none, none, none, none, none,
  none, some w43, none, none, some w44858, none, none, none, none, none, none, none,
  none, some w46, some w498, some w2274, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w45105, none, none, none, none, none, none, none, none, none, none,
  none, none, some w496, some w480, some w380, some w29, some w35914, some w20816, some w880, some w108, some w64, none,
  none, none, some w48, some w389, some w33, none, some w20815, some w879, some w2136, some w38678, none, none,
  none, none, none, some w1886, some w1264, none, none, some w36, some w102, none, none, none,
  none, none, some w520, some w57, none, none, none, none, some w1836, none, none, none,
  none, none, some w585, some w54, none, none, some w38675, some w1938, none, none, none, none,
  none, none, some w647, some w55, none, some w38673, some w39209, none, none, none, none, none,
  none, none, some w717, some w60, some w569, some w2318, none, none, none, none, none, none,
  none, none, some w762, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6604, none, none, none, none, some w33971, none, none, none,
  none, none, none, none, none, none, none, some w6241
]
private def group25_pathWords38 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 0, 0, 581519971105, 654820287265, 705825379105, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 581519971090, 654820287250, 705825379090, 761174385986, 0, 0,
  0, 0, 371390562835, 0, 0, 0, 0, 728121033235, 760818858131, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 760806405716, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 704932054885, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 760823912566, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760806524263, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 726673938040, 760807183992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761174385994, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792745505, 31764157217, 36344996641, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630611730, 23211909906, 0, 31764157202, 36344996626, 40926267954, 44114086194, 0, 0,
  0, 0, 0, 23211910179, 27793179155, 0, 0, 40926265875, 45507564579, 0, 0, 0,
  0, 0, 23211880740, 27793174820, 0, 0, 0, 0, 47573399124, 0, 0, 0,
  0, 0, 27792708165, 32373936709, 0, 0, 44060739429, 47550400357, 0, 0, 0, 0,
  0, 0, 32366470230, 36946650198, 0, 44058253430, 47550407766, 0, 0, 0, 0, 0,
  0, 0, 36827186535, 41390589287, 45417121127, 47550448999, 0, 0, 0, 0, 0, 0,
  0, 0, 39479170680, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1737044549, 0, 0, 0, 0, 2971900485, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2971903062
]⟩

private def group25_seed38 : TriangleEightLiftSeed :=
  {
    report := ⟨53636760617495, group25_pathWords38, 3, [4, 5, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords38.checked 53636760617495 = true from checked_of_cells (cells := group25_pathCells38) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells39 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1668, none, some w42368, none, some w869, some w61, none, none,
  none, none, some w19, none, none, some w42367, none, some w868, none, none, none, none,
  none, none, some w1126, none, none, none, none, some w30, none, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, some w819, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, none, some w8339, none, none, none, none, none, none,
  none, some w43, none, some w984, some w6362, none, none, none, none, none, none, none,
  none, some w46, none, some w2274, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w29, some w2631, some w1720, some w880, some w108, some w64, none,
  none, none, some w48, some w71, some w33, none, some w36495, some w879, some w2136, none, some w3476, none,
  none, none, none, some w1886, some w1264, some w826, some w37022, some w36, some w102, some w3774, none, none,
  none, none, some w95, some w57, none, some w1061, none, none, some w10730, none, none, none,
  none, none, some w99, some w1056, some w1426, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, some w1681, some w2318, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w39211, none, none, none, none, none, none, none, none,
  none, none, some w4078, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2474, none, none, some w13559, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1666
]
private def group25_pathWords39 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517918204705, 0, 654820287265, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 517918204690, 0, 654820287250, 0, 0, 0, 0,
  0, 0, 371390562835, 0, 0, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 581592879685, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 761052960886, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 700386208135, 761052621191, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807183992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793179185, 32369885745, 36344996641, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 0, 32369887794, 36344996626, 40926267954, 0, 47574508866, 0,
  0, 0, 0, 23211910179, 27793179155, 32369885715, 36349559315, 40926265875, 45507564579, 47551179171, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 36349554980, 0, 0, 47550469716, 0, 0, 0,
  0, 0, 27793175109, 31837065797, 36349555269, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43793082759, 47550448999, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47550449001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565788826, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165637, 0, 0, 2971904357, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2971948664
]⟩

private def group25_seed39 : TriangleEightLiftSeed :=
  {
    report := ⟨53644276810263, group25_pathWords39, 3, [4, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group25_pathWords39.checked 53644276810263 = true from checked_of_cells (cells := group25_pathCells39) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells40 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w1041, some w892, none, some w43946, some w61, none, none,
  none, none, some w19, none, none, some w891, none, none, none, some w45114, none, none,
  none, none, none, some w648, some w42182, none, some w43945, some w30, some w44918, none, none, none,
  none, some w45, none, none, none, some w760, none, some w300, none, none, none, none,
  none, some w40, none, none, some w1180, none, some w356, none, none, none, none, none,
  none, some w42, none, none, none, some w3939, none, none, none, none, none, none,
  none, some w43, some w43399, none, some w5745, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w45026, none, none, none, none, none, none, none, none, none, none,
  none, none, some w34977, some w35099, some w35321, some w29, some w35880, some w36310, none, some w754, some w64, none,
  none, none, some w48, some w35320, some w33, some w35879, some w1517, none, some w759, none, none, none,
  none, none, none, none, some w35796, some w727, none, some w36, some w38702, none, none, none,
  none, none, some w95, some w57, none, some w784, some w1171, none, some w39530, none, none, none,
  none, none, some w99, some w54, none, some w1809, some w1409, some w5708, none, none, none, none,
  none, none, some w101, some w55, some w37718, none, some w6725, none, none, none, none, none,
  none, none, some w105, some w60, none, some w39215, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w39216, none, none, none, none, none, none, none, none,
  none, none, some w39269, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2475, none, some w1755, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w34121
]
private def group25_pathWords40 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508224447265, 0, 662875685425, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 508224447250, 0, 0, 0, 761187956802, 0, 0,
  0, 0, 0, 444690940435, 508326068755, 0, 662875685395, 728121033235, 760822064547, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 654820651300, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 662249441125, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 760807523414, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 653943612775, 0, 761192269159, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052821082, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805650481, 15659926561, 19451454241, 23211909921, 27787633441, 31770379297, 0, 40926290721, 45507564577, 0,
  0, 0, 15729124674, 19451454226, 23211909906, 27787633426, 31764027954, 0, 40926290706, 0, 0, 0,
  0, 0, 0, 0, 27289731603, 32374080019, 0, 40926265875, 44400394771, 0, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 36345360676, 40926290724, 0, 47574247300, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 47550470213, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40871475798, 0, 47574516822, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 47550452871, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47550452873, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551379034, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586985831, 0, 2972861799, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2973389961
]⟩

private def group25_seed40 : TriangleEightLiftSeed :=
  {
    report := ⟨54185459466775, group25_pathWords40, 3, [6, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords40.checked 54185459466775 = true from checked_of_cells (cells := group25_pathCells40) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells41 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, some w1041, some w22262, none, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w3250, none, none,
  none, none, none, some w648, some w22261, none, none, some w30, some w3125, none, none, none,
  none, some w45, none, none, none, some w760, none, some w300, none, none, none, none,
  none, some w40, some w1071, none, none, none, some w356, none, none, none, none, none,
  none, some w42, none, none, none, some w12320, none, none, none, none, none, none,
  none, some w43, some w1193, none, some w44904, none, none, none, none, none, none, none,
  none, some w46, none, none, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w4519, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1292, some w1316, some w1186, some w29, some w1197, some w20847, none, some w754, some w64, none,
  none, none, some w48, some w1185, some w33, none, none, none, some w759, none, none, none,
  none, none, none, none, some w20788, some w727, none, some w36, some w1137, none, none, none,
  none, none, some w1305, some w57, some w20867, some w784, some w21161, none, some w5152, none, none, none,
  none, none, some w1407, some w54, none, none, none, some w533, none, none, none, none,
  none, none, some w101, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, some w1548, some w2937, none, none, none, none, none, none,
  none, none, some w1014, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1047, some w2636, none, none, none, none, none, none, none, none,
  none, none, some w6720, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2475, none, some w1755, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5386
]
private def group25_pathWords41 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 509115449905, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192277314, 0, 0,
  0, 0, 0, 444690940435, 509115449875, 0, 0, 728121033235, 760818862499, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 654820651300, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 509115306565, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 760819128438, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 662249428615, 0, 760819128423, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 31819715617, 0, 40926290721, 45507564577, 0,
  0, 0, 15729124674, 18631729938, 23211909906, 0, 0, 0, 40926290706, 0, 0, 0,
  0, 0, 0, 0, 28079112723, 32374080019, 0, 40926265875, 45506445843, 0, 0, 0,
  0, 0, 23229772068, 27793174820, 32318828836, 36345360676, 40908763428, 0, 47574517332, 0, 0, 0,
  0, 0, 28078969413, 32373936709, 0, 0, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 43774137991, 47550470247, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589288, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137993, 47565788809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178906, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586985831, 0, 2972861799, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2971948681
]⟩

private def group25_seed41 : TriangleEightLiftSeed :=
  {
    report := ⟨54185509798423, group25_pathWords41, 3, [6, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords41.checked 54185509798423 = true from checked_of_cells (cells := group25_pathCells41) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells42 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w41528, some w682, some w1461, none, some w43459, some w61, none, none,
  none, none, some w19, none, some w681, none, none, some w43458, none, none, none, none,
  none, none, some w41527, none, some w1115, none, none, some w30, none, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, some w1020, some w1172, none, some w3249, none, none, none, none, none,
  none, some w42, none, none, none, some w3500, none, none, none, none, none, none,
  none, some w43, none, none, some w9040, none, none, none, none, none, none, none,
  none, some w46, none, some w44860, none, none, none, none, none, none, none, none,
  none, some w49, some w45116, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w815, some w36106, some w1439, some w36877, some w108, some w64, none,
  none, none, some w48, some w71, some w830, some w1136, none, some w36876, some w37795, none, some w3477, none,
  none, none, none, some w35551, some w36105, some w1889, some w1215, some w36, some w102, some w3022, none, none,
  none, none, some w95, some w57, none, none, some w1293, none, some w7629, none, none, none,
  none, none, some w99, some w54, some w1364, some w1756, none, some w39220, none, none, none, none,
  none, none, some w101, some w55, some w37787, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, none, some w39217, none, none, none, none, none, none,
  none, none, some w106, some w58, some w39535, none, none, none, none, none, none, none,
  none, none, some w98, some w652, none, none, none, none, none, none, none, none,
  none, none, some w5712, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4666, none, some w1666, none, none, none, none, none, none,
  none, none, none, none, some w5641
]
private def group25_pathWords42 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 0, 654786863905, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 434991899410, 0, 0, 654786863890, 0, 0, 0, 0,
  0, 0, 372211401235, 0, 517986402835, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 591146403685, 654825427525, 0, 760807524165, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 761192281174, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760818870663, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 760807314552, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761188927369, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 28614017585, 32374150177, 36311573281, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0, 36311573266, 40924178994, 0, 47574517570, 0,
  0, 0, 0, 23263212579, 28614017555, 32374150179, 36950065683, 40926265875, 45507564579, 47551318435, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 40926589220, 0, 47550470260, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 47550457669, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 40923960230, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 47550457159, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47574307960, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565797530, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2586911864, 0, 2971948664, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2972862345
]⟩

private def group25_seed42 : TriangleEightLiftSeed :=
  {
    report := ⟨55284954579479, group25_pathWords42, 3, [7, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 24,
    validPaths := (show group25_pathWords42.checked 55284954579479 = true from checked_of_cells (cells := group25_pathCells42) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells43 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w892, none, none, some w61, none, none,
  none, none, some w19, none, none, some w891, none, none, none, none, none, none,
  none, none, none, none, some w1115, none, none, some w30, none, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, none, some w1172, none, some w44862, none, none, none, none, none,
  none, some w42, none, none, none, some w3939, none, none, none, none, none, none,
  none, some w43, none, none, some w5745, none, none, none, none, none, none, none,
  none, some w46, none, some w9892, none, none, none, none, none, none, none, none,
  none, some w49, some w44861, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w138, some w20627, some w1083, some w20859, some w2135, some w21160, some w64, none,
  none, none, some w48, some w71, some w20626, some w1087, some w20858, none, some w21159, none, some w39539, none,
  none, none, none, some w35548, none, some w36369, some w1215, some w36, some w102, some w39270, none, none,
  none, none, some w95, some w57, none, none, some w1293, none, some w39221, none, none, none,
  none, none, some w99, some w54, some w1364, some w1756, some w1409, some w39540, none, none, none, none,
  none, none, some w101, some w55, some w1721, none, some w6725, none, none, none, none, none,
  none, none, some w105, some w60, none, some w39273, none, none, none, none, none, none,
  none, none, some w106, some w58, some w39218, none, none, none, none, none, none, none,
  none, none, some w98, some w39536, none, none, none, none, none, none, none, none,
  none, none, some w39406, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w33497, none, some w13584, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8793
]
private def group25_pathWords43 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 508224447250, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 517986402835, 0, 0, 728121033235, 0, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 654825427525, 0, 760807323717, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 760807523414, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 761192269159, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 761052621464, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 760807314569, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22690571041, 27188110113, 32285041441, 36950065713, 40874976033, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 22690571026, 27188110098, 32285041426, 0, 40874976018, 0, 47574317122, 0,
  0, 0, 0, 23263199763, 0, 31853134355, 36950065683, 40926265875, 45507564579, 47551379107, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 40926589220, 0, 47550457732, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 47574317125, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 41390590070, 0, 47574516822, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 47551388263, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47550457160, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47574307977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565801322, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554477157, 0, 2973407301, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2973394825
]⟩

private def group25_seed43 : TriangleEightLiftSeed :=
  {
    report := ⟨55284971094551, group25_pathWords43, 3, [4, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 28,
    validPaths := (show group25_pathWords43.checked 55284971094551 = true from checked_of_cells (cells := group25_pathCells43) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells44 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w41350, none, some w42342, some w538, none, some w61, none, none,
  none, none, some w19, some w41349, none, some w42341, some w537, none, none, some w45119, none, none,
  none, none, none, none, some w1115, none, none, some w30, some w44925, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, some w42339, none, some w1172, some w1034, some w45120, none, none, none, none, none,
  none, some w42, none, none, none, none, none, none, none, none, none, none,
  none, some w43, none, none, some w4106, none, none, none, none, none, none, none,
  none, some w46, none, some w4736, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w45027, none, none, none, none, none, none, none, none, none, none,
  none, none, some w34983, some w35103, some w35337, some w29, none, some w710, some w37205, some w108, some w64, none,
  none, none, some w48, some w35336, some w33, none, some w709, some w37204, none, none, none, none,
  none, none, none, some w676, none, some w1889, some w1215, some w36, some w38723, none, none, none,
  none, none, some w95, some w57, none, none, some w1293, none, some w39541, none, none, none,
  none, none, some w99, some w54, some w1364, some w1756, some w1440, some w9711, none, none, none, none,
  none, none, some w101, some w55, none, some w1222, some w4705, none, none, none, none, none,
  none, none, some w105, some w60, none, some w5982, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w98, some w39219, none, none, none, none, none, none, none, none,
  none, none, some w39278, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w33478, none, some w9537, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w34125
]
private def group25_pathWords44 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 363335164690, 0, 517884781330, 581519909650, 0, 0, 761189075266, 0, 0,
  0, 0, 0, 0, 517986402835, 0, 0, 728121033235, 760823183011, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 517881281125, 0, 654825427525, 700386477925, 761189075269, 0, 0, 0, 0, 0,
  0, 517982987350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760807507303, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 761192011384, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052890986, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 23211909921, 0, 31764095777, 36848444193, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 19737781010, 23211909906, 0, 31764095762, 36848444178, 0, 0, 0, 0,
  0, 0, 0, 23211885075, 0, 32374150179, 36950065683, 40926265875, 44686721555, 0, 0, 0,
  0, 0, 23211909924, 27793174820, 0, 0, 40926589220, 0, 47574317204, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 36350136901, 40926589509, 43793352549, 47551448933, 0, 0, 0, 0,
  0, 0, 32373941334, 36946650198, 0, 43774154870, 47550469206, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 47574500711, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43793082249, 47550457161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551448938, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2485205605, 0, 2971904325, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2973394249
]⟩

private def group25_seed44 : TriangleEightLiftSeed :=
  {
    report := ⟨55287101800983, group25_pathWords44, 3, [4, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords44.checked 55287101800983 = true from checked_of_cells (cells := group25_pathCells44) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells45 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, some w1461, some w16815, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w2276, none, none,
  none, none, none, none, some w1115, some w14193, none, some w30, some w2378, none, none, none,
  none, some w45, none, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, some w16821, some w1172, none, some w356, none, none, none, none, none,
  none, some w42, some w901, none, none, none, none, none, none, none, none, none,
  none, some w43, none, none, some w9040, none, none, none, none, none, none, none,
  none, some w46, some w1099, some w44895, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w2581, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1031, some w1018, some w878, some w29, none, some w1439, some w16264, some w108, some w64, none,
  none, none, some w48, some w877, some w33, none, none, none, none, none, none, none,
  none, none, none, none, none, some w13761, some w855, some w36, some w889, none, none, none,
  none, none, some w1032, some w57, none, some w16272, some w1293, none, some w3231, none, none, none,
  none, none, some w1104, some w54, some w1364, some w21146, none, some w533, none, none, none, none,
  none, none, some w1221, some w55, none, none, some w521, none, none, none, none, none,
  none, none, some w105, some w60, none, some w39248, none, none, none, none, none, none,
  none, none, some w106, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w864, some w2102, none, none, none, none, none, none, none, none,
  none, none, some w5981, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2474, none, none, some w10527, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1666
]
private def group25_pathWords45 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 582410912305, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192211778, 0, 0,
  0, 0, 0, 0, 517986402835, 582410912275, 0, 728121033235, 760818858403, 0, 0, 0,
  0, 371390558500, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 590400918085, 654825427525, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 582407496790, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 760818870663, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 700386207640, 760818870648, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052620698, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32374150177, 36400682017, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630681362, 23211909906, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0,
  0, 0, 23212994852, 27793174820, 0, 36900057380, 40926589220, 0, 47574513236, 0, 0, 0,
  0, 0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32651682902, 36946650198, 0, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946724199, 41390589287, 0, 47551179415, 0, 0, 0, 0, 0, 0,
  0, 0, 41391773304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774137977, 47565788793, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47551178650, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165637, 0, 0, 2973407077, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2971948664
]⟩

private def group25_seed45 : TriangleEightLiftSeed :=
  {
    report := ⟨55302134186519, group25_pathWords45, 3, [4, 7, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 19,
    validPaths := (show group25_pathWords45.checked 55302134186519 = true from checked_of_cells (cells := group25_pathCells45) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells46 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, some w1384, none, none, some w1127, none, some w61, none, none,
  none, some w216, some w19, some w1383, none, none, some w3365, none, some w253, none, none, none,
  none, none, none, none, none, some w803, none, some w30, some w2324, none, none, none,
  none, some w221, none, none, none, none, none, some w300, none, none, none, none,
  none, some w223, none, none, none, none, some w356, none, none, none, none, none,
  none, some w224, none, some w3492, none, some w3940, none, none, none, none, none, none,
  none, some w229, none, none, none, none, none, none, none, none, none, none,
  none, some w230, none, some w9039, none, none, none, none, none, none, none, none,
  none, some w238, some w220, none, none, none, none, none, none, none, none, none,
  none, some w1000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w370, some w138, some w29, some w2010, none, some w1365, some w108, some w64, none,
  none, none, some w48, some w71, some w33, some w1963, none, some w3763, some w371, some w270, some w13954, none,
  none, none, none, none, none, none, some w3903, some w36, some w294, some w2635, none, none,
  none, none, some w637, some w257, none, none, none, none, some w4915, none, none, none,
  none, none, some w735, some w261, none, some w3598, none, some w533, none, none, none, none,
  none, none, some w777, some w3464, some w8194, none, some w521, none, none, none, none, none,
  none, none, some w791, some w278, none, some w4079, none, none, none, none, none, none,
  none, none, some w701, some w262, some w249, none, none, none, none, none, none, none,
  none, none, some w560, some w652, none, none, none, none, none, none, none, none,
  none, none, some w3023, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5105, none, some w3743, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7048
]
private def group25_pathWords46 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 591218950705, 0, 728121033265, 0, 0,
  0, 251665994770, 298089816850, 371390558530, 0, 0, 591218950450, 0, 728121033010, 0, 0, 0,
  0, 0, 0, 0, 0, 591218950675, 0, 728121033235, 761373624739, 0, 0, 0,
  0, 371390558740, 0, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690800965, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517983048790, 0, 654885131350, 0, 761320347766, 0, 0, 0, 0, 0, 0,
  0, 591147386215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662265157240, 0, 760818858648, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700637865865, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 760818858138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 0, 36951184417, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0, 36951184402, 40926265650, 45507564562, 47585851954, 0,
  0, 0, 0, 0, 0, 0, 36951184403, 40926265875, 45507564563, 47551178659, 0, 0,
  0, 0, 23211909908, 27793175060, 0, 0, 0, 0, 47550461524, 0, 0, 0,
  0, 0, 27793174853, 32373940549, 0, 40930320709, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373937238, 36409840726, 40930317398, 0, 47550470262, 0, 0, 0, 0, 0,
  0, 0, 36946658663, 41391572327, 0, 47582521735, 0, 0, 0, 0, 0, 0,
  0, 0, 41390724728, 43789866616, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43776305033, 47551178633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565788794, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973270, 0, 2973407350, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2974115721
]⟩

private def group25_seed46 : TriangleEightLiftSeed :=
  {
    report := ⟨57483977572895, group25_pathWords46, 3, [5, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 19,
    validPaths := (show group25_pathWords46.checked 57483977572895 = true from checked_of_cells (cells := group25_pathCells46) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

private def group25_pathCells47 : List (Option (WordWitness 11)) := [
  none, some w44, some w32, some w20, none, none, none, some w1127, none, some w61, none, none,
  none, none, some w19, none, none, none, none, none, none, some w2952, none, none,
  none, none, none, none, none, some w803, none, some w30, some w2865, none, none, none,
  none, some w45, some w953, none, none, none, none, some w300, none, none, none, none,
  none, some w40, none, none, none, none, some w356, none, none, none, none, none,
  none, some w42, some w1050, some w925, none, some w2652, none, none, none, none, none, none,
  none, some w43, none, none, none, none, none, none, none, none, none, none,
  none, some w46, none, some w45022, none, none, none, none, none, none, none, none,
  none, some w49, some w220, none, none, none, none, none, none, none, none, none,
  none, some w3372, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1236, some w1192, some w1086, some w29, some w934, none, some w1365, some w108, some w64, none,
  none, none, some w48, some w1095, some w33, some w933, none, none, none, none, some w2575, none,
  none, none, none, none, none, none, some w16289, some w36, some w1063, some w2635, none, none,
  none, none, some w1246, some w57, none, none, none, none, some w4915, none, none, none,
  none, none, some w99, some w54, none, some w1155, none, some w533, none, none, none, none,
  none, none, some w101, some w948, some w1382, none, some w2638, none, none, none, none, none,
  none, none, some w899, some w60, none, none, none, none, none, none, none, none,
  none, none, some w923, some w58, some w249, none, none, none, none, none, none, none,
  none, none, some w1048, some w2319, none, none, none, none, none, none, none, none,
  none, none, some w3023, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w13527, some w1475, none, some w33975, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6607, none, some w5387, none, none, none, none, none, none,
  none, none, none, none, some w9538
]
private def group25_pathWords47 : PathTable 11 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591218950705, 0, 728121033265, 0, 0,
  0, 0, 298089816850, 0, 0, 0, 0, 0, 0, 761192281410, 0, 0,
  0, 0, 0, 0, 0, 591218950675, 0, 728121033235, 760818928035, 0, 0, 0,
  0, 371390558500, 435815067940, 0, 0, 0, 0, 761192281684, 0, 0, 0, 0,
  0, 444690797125, 0, 0, 0, 0, 760807524197, 0, 0, 0, 0, 0,
  0, 517982987350, 591146403190, 654885069910, 0, 760807524182, 0, 0, 0, 0, 0, 0,
  0, 591146403175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 662249428600, 0, 761052625560, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 700386207625, 761052620681, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 761052625050, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36951184417, 40926265905, 45507564577, 0,
  0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0, 0, 0, 0, 47574377794, 0,
  0, 0, 0, 0, 0, 0, 36951114259, 40926265875, 45507494419, 47551178659, 0, 0,
  0, 0, 23498207524, 27793174820, 0, 0, 0, 0, 47550461524, 0, 0, 0,
  0, 0, 27793175109, 32373936709, 0, 40930316869, 0, 47574517605, 0, 0, 0, 0,
  0, 0, 32373941334, 36409779286, 40930321494, 0, 47574517590, 0, 0, 0, 0, 0,
  0, 0, 36946650199, 41390589287, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 41390589304, 43774137976, 47565788792, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 43774138249, 47565789065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 47565788794, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275615830, 2586911830, 0, 2971903830, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2586985848, 0, 2972861816, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2971948937
]⟩

private def group25_seed47 : TriangleEightLiftSeed :=
  {
    report := ⟨57483978097175, group25_pathWords47, 3, [5, 7, 8, 10]⟩,
    ears := ⟨#[]⟩,
    edges := 20,
    validPaths := (show group25_pathWords47.checked 57483978097175 = true from checked_of_cells (cells := group25_pathCells47) (by decide) (by decide +kernel)),
    validEars := by decide +kernel,
    validBudget := by decide +kernel }

def liftSeeds0 : Array TriangleEightLiftSeed := #[group25_seed0, group25_seed1, group25_seed2, group25_seed3, group25_seed4, group25_seed5, group25_seed6, group25_seed7, group25_seed8, group25_seed9, group25_seed10, group25_seed11, group25_seed12, group25_seed13, group25_seed14, group25_seed15, group25_seed16, group25_seed17, group25_seed18, group25_seed19, group25_seed20, group25_seed21, group25_seed22, group25_seed23, group25_seed24, group25_seed25, group25_seed26, group25_seed27, group25_seed28, group25_seed29, group25_seed30, group25_seed31, group25_seed32, group25_seed33, group25_seed34, group25_seed35, group25_seed36, group25_seed37, group25_seed38, group25_seed39, group25_seed40, group25_seed41, group25_seed42, group25_seed43, group25_seed44, group25_seed45, group25_seed46, group25_seed47]

end RamseyC11.CliqueProfiles.Ear3Length8
end
