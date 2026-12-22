module
import Lean
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part01Segment009


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group56_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1543, none, some w13427, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w13424, none, none, none, none, none,
  some w1252, none, some w13336, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w8073, none, none, none, none, none, none, some w4, some w3561, none,
  none, some w1177, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w32081, some w13492, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26099, some w10116, some w14, some w5803, some w275, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, some w18249, some w289, some w1693, none, some w19080,
  none, none, none, some w18077, some w319, some w26604, some w3659, none, some w16, some w29984, none, none,
  none, none, some w73, some w406, some w956, some w1109, some w28712, some w15490, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w19294, none, none, none, none, none, none, none, some w115,
  some w15287, some w15487, none, none, none, none, none, none, none, none, some w28709, some w37,
  none, none, none, none, none, none, none, none, none, some w29162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17651, some w11231, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group56_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 507415927345, 0, 662268381025,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  662253831490, 0, 0, 0, 0, 0, 361337686435, 0, 507112688035,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662265296980, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253487495, 728085180775, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728984673, 17823210033, 23211909921, 26379590193, 31768290081, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 26099680578, 31768290066,
  36946666818, 0, 43778540866, 0, 0, 0, 17740171683, 22588918179, 26076350883,
  31713495459, 0, 40926265875, 45505324563, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946712148, 41390864468, 45505450788, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45505323798, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40890413415, 45505323367, 0,
  0, 0, 0, 0, 0, 0, 0, 41390842968, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778196873, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555650407, 2844082791,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group56_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592530455, group56_pathWords0, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group56_pathWords0.checked 17901592530455 = true from checked_of_cells (cells := group56_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, none, some w695, some w11, none, none,
  some w26, some w2, some w285, none, some w422, none, some w6574, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w309, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2806, some w275, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, some w7318, some w289, some w607, some w124, some w88,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, none, some w7432, none, none, none, none,
  none, some w239, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w2303, none, none, none, none, none, none, none, some w268,
  some w2393, some w9408, none, none, none, none, none, none, none, none, some w337, some w114,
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
private def group56_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 0, 662338819105,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  662338819090, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 26752865313, 31768290081, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 26752865298, 31768290066,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 0, 45505458708, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40890405735, 45505319783, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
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

private def group56_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592531487, group56_pathWords1, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group56_pathWords1.checked 17901592531487 = true from checked_of_cells (cells := group56_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, none, some w6574, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w699, none, some w32170, some w580, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w11781, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w275, none,
  some w11527, some w1037, none, none, none, some w51, some w15, some w7318, some w289, some w607, some w124, some w88,
  none, none, none, none, none, none, none, none, some w123, some w176, none, none,
  none, none, some w201, some w986, some w2148, some w3996, some w1116, some w7432, none, none, none, none,
  none, some w146, some w86, none, some w564, some w897, none, none, none, none, none, none,
  some w159, some w90, some w2151, some w13254, none, none, none, none, none, none, none, some w200,
  some w13096, some w7431, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12473, none, none,
  none, none, some w5784, some w8460, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14691, some w9187,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 0,
  662338819090, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508292641300, 0, 662338818580, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728085111655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31768290081, 0,
  41396176161, 45507564081, 0, 0, 0, 18630613554, 23211909906, 26752865298, 31768290066,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946989588, 40926257940, 45505458708, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41390594166, 45505319478, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40890344295, 45505188711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166500626, 0, 0,
  0, 0, 2587251730, 2844091154, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555785748, 2844074772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592531599, group56_pathWords2, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group56_pathWords2.checked 17901592531599 = true from checked_of_cells (cells := group56_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w2806, some w275, some w188,
  some w11527, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w3680, none,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, none, some w10301, some w2550, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w2303, none, none, none, none, none, none, none, some w200,
  some w2393, some w7431, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, some w6051, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6053, none, none, some w5793,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11229
]
private def group56_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 26752865313, 31768290081, 36946990113,
  41396176161, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 41396176194, 0, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 41396176164, 45505458468, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40890405735, 45505188711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 1985518129,
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018914596, 0, 0, 2844091172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844074855
]⟩

private def group56_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592531607, group56_pathWords3, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords3.checked 17901592531607 = true from checked_of_cells (cells := group56_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w6573, none, none, none,
  some w26, some w2, some w698, none, some w422, none, some w6574, some w50, none, none, none, none,
  some w609, none, some w6989, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w757, none, none, none, none, none, none, some w31, some w2835, none,
  none, some w374, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w32156, some w6599, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25823, none, some w12796, none, none, some w275, none,
  some w15340, none, none, none, none, some w51, none, none, some w289, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3401, none, some w6946, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7394, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14452, none, some w2735,
  none, none, some w6400, none, some w11163, none, none, none, none, some w12473, none, none,
  some w9120, none, some w5784, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17451, none, some w14691, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11149
]
private def group56_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662270608705,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 0,
  662338819090, 728121033010, 0, 0, 0, 0, 361086028195, 0, 507364346275,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662333113735, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10261988673, 0, 18666370593, 0, 0, 31768290081, 0,
  41396176193, 0, 0, 0, 0, 18630613554, 0, 0, 31768290066,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32373957140, 0, 41391913044, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40890348135, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643340849, 0, 1166500641, 0, 0, 2023372321,
  0, 2586993985, 0, 0, 0, 0, 1166500626, 0, 0,
  1985518130, 0, 2587251730, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018914836, 0, 2555785748, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555646567
]⟩

private def group56_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592533519, group56_pathWords4, 2, [0, 1, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords4.checked 17901592533519 = true from checked_of_cells (cells := group56_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w19538, none, none, none, none, none,
  some w26, some w2, some w136, none, some w19537, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, some w833, none,
  some w32097, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w32096, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25767, none, some w18128, some w14, none, some w275, none,
  none, none, none, none, none, some w18127, some w15, none, some w289, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, some w2148, none, none, none, none, none, none, none,
  none, none, some w86, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11034, none, some w1008,
  some w1410, none, some w6051, none, none, none, none, none, none, some w2064, some w23775, none,
  some w24111, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17336, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w2204
]
private def group56_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 507972789025, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 507972789010, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662265161605, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265161095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572996673, 0, 18883388193, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 0, 18883388178, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 31768290068, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312257, 0, 1166648097, 1450744369, 0, 1985518129,
  0, 0, 0, 0, 0, 0, 1166648082, 1484144946, 0,
  2018918706, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1486500372, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077
]⟩

private def group56_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592535567, group56_pathWords5, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords5.checked 17901592535567 = true from checked_of_cells (cells := group56_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w3185, some w2907, some w499, none, some w11, none, none,
  some w26, some w2, some w285, some w636, some w2834, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w0, none, none, none, none, some w27, some w2259,
  some w699, some w97, none, some w5102, none, none, none, none, none, some w31, none, some w4414,
  none, none, none, none, none, none, none, none, some w34, none, some w32062, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w32061, none, none, none, none, none,
  none, none, none, none, none, some w32477, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, none, some w139, none, some w10144, none, none,
  none, none, none, none, none, some w51, none, some w9229, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w986, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, some w1411, none, none, none, none, none, none, none, some w2064, none, some w3052,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6392
]
private def group56_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 442991417905, 508292641345, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 508292641090, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662251403350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251402840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417795465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 0, 18630613553, 0, 27256304193, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 27256303938, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256304148, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1703518994,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703355156
]⟩

private def group56_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592592927, group56_pathWords6, 2, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords6.checked 17901592592927 = true from checked_of_cells (cells := group56_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w30096, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, some w9436, some w549, none, some w12, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w2259,
  some w699, some w97, none, some w5102, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, none, some w32134, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w32133, none, none, none, none, none,
  none, none, none, none, none, some w32565, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, none, some w275, none,
  some w80, some w7994, none, none, none, some w51, some w15, some w10145, some w289, some w1199, some w85, some w88,
  none, none, none, none, some w767, none, some w6462, none, some w123, some w2682, none, none,
  none, none, some w201, some w986, some w2148, some w407, some w7938, some w5299, none, none, none, none,
  none, some w239, some w86, some w284, some w13133, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w15488, none, none, none, none, none, none, none, none, some w2897, some w29289,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, none,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3054
]
private def group56_pathWords7 : PathTable 10 := ⟨#[
  0, 169207243585, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 508292641810, 591146538610,
  0, 728121033490, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662298589270, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662298588760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172770185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 0, 31768290081, 0,
  40926266145, 45505475121, 0, 0, 0, 18630613554, 23211909906, 27256304658, 31768290066,
  36946859634, 40926266130, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  30622976419, 0, 40926265635, 45505475091, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946736724, 40892834580, 45505475092, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41393661797, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45505327399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43823298136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844205844
]⟩

private def group56_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592592943, group56_pathWords7, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group56_pathWords7.checked 17901592592943 = true from checked_of_cells (cells := group56_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w440, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, none, some w19971, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, some w3270, some w275, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w289, some w1199, some w85, some w204,
  none, none, none, some w5235, none, some w4572, none, none, some w16, some w2682, none, none,
  none, none, some w73, some w406, some w956, some w407, some w18867, some w19298, none, none, none, none,
  none, some w87, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w115,
  some w35, some w15488, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12732
]
private def group56_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 508292641825, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 0, 728087601460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 27256304673, 31768290081, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 31768290066,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946736724, 40892834100, 45505475124, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505327399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844092196
]⟩

private def group56_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592592951, group56_pathWords8, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group56_pathWords8.checked 17901592592951 = true from checked_of_cells (cells := group56_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w30652,
  some w699, some w3311, none, some w5102, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w51, none, some w4145, none, none, none, some w88,
  none, none, none, some w2742, none, some w26797, none, none, none, some w2682, none, none,
  none, none, none, some w986, none, none, none, some w5299, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2903, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, some w2064, none, some w3052,
  none, none, none, some w1641, none, none, none, some w9962, none, some w9987, none, none,
  none, some w2166, none, none, none, none, none, some w6392, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group56_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442979943700,
  508292641300, 591147787540, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 0, 27132598386, 0,
  0, 0, 45507564562, 0, 0, 0, 18541414819, 0, 27683817891,
  0, 0, 0, 45505475091, 0, 0, 0, 0, 0,
  27256304148, 0, 0, 0, 45505475092, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 1166648082, 0, 1703518994,
  0, 0, 0, 2844222738, 0, 0, 0, 1093110179, 0,
  1736786211, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1703355156, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group56_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592592975, group56_pathWords9, 2, [1, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords9.checked 17901592592975 = true from checked_of_cells (cells := group56_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, none, some w600, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w19484,
  some w699, some w97, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w213, some w2533, some w14, some w18315, some w275, none,
  some w1299, some w1037, none, none, none, some w51, some w15, none, some w289, none, some w124, some w88,
  none, none, none, none, some w767, none, some w6462, none, some w123, some w176, none, none,
  none, none, some w5802, some w986, some w18405, some w407, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w159, some w90, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w2897, some w114,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9113, none, none, none, some w9187,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8441
]
private def group56_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 443011408660,
  508292641300, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15729124641, 18563504689, 23211909921, 27688213041, 31768290081, 0,
  41391973697, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  30622976419, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27256304148, 30694548244, 36946736724, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736778516, 0, 0, 0, 2844074772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735896662
]⟩

private def group56_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592593039, group56_pathWords10, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group56_pathWords10.checked 17901592593039 = true from checked_of_cells (cells := group56_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, none, some w477, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  some w699, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3877, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w1443, some w14, some w1688, some w275, some w1575,
  some w1299, some w141, none, none, none, some w51, some w15, none, some w289, none, some w124, some w142,
  none, none, none, none, some w767, none, some w6462, none, some w123, some w2682, none, none,
  none, none, some w3652, some w986, some w2148, some w407, some w684, some w5299, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w2897, some w114,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14553, none, none, none, some w12730,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group56_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  508292641300, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18583488289, 23211909921, 27173422881, 31768290081, 36946929441,
  41391973697, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 22567946659, 0,
  30622976419, 0, 40926265635, 45505475091, 0, 0, 0, 0, 22457905684,
  27256304148, 31768290068, 36946736724, 40926261780, 45505475092, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782356, 0, 0, 0, 2844078612, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group56_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592593167, group56_pathWords11, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group56_pathWords11.checked 17901592593167 = true from checked_of_cells (cells := group56_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w636, some w9435, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w2259,
  some w699, some w97, some w32118, some w5102, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w30820, none, some w32117, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w32110, none, none, none, none, none,
  none, none, none, none, none, some w32536, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, none, some w275, none,
  some w1299, some w7994, none, none, none, some w10113, some w15, some w8482, some w289, none, some w124, some w88,
  none, none, none, none, some w767, none, some w6462, none, some w123, some w2682, none, none,
  none, none, some w201, some w986, some w2148, some w5276, some w7938, some w5299, none, none, none, none,
  none, some w239, some w86, some w284, some w5851, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w29247, none, none, none, none, none, none, none, some w268,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w2897, some w29239,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6392, none, none, some w17654, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w7837, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 507147491890, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 662271710740, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 490609333270, 0, 662271710230, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662271562840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700740355465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 0, 31768290081, 0,
  41391973697, 45505475121, 0, 0, 0, 17554774578, 23211909906, 26111154738, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  30622976419, 0, 40926265635, 45505475091, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946736660, 40892834580, 45505475092, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41391972677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 43796419606, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43796272216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703355156, 0, 0, 2555802132, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2844205846, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592593935, group56_pathWords12, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group56_pathWords12.checked 17901592593935 = true from checked_of_cells (cells := group56_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w3185, some w1558, none, some w13427, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w13424, none, none, none, none, some w1952,
  some w1252, none, some w13336, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, some w32083, some w2570, none, none, none, none, none, some w4, none, some w5082,
  none, some w1177, none, none, none, none, none, none, some w30822, none, some w129, none,
  none, none, none, none, none, none, none, some w4202, none, some w13492, none, none,
  none, none, none, none, none, none, some w32084, none, none, none, none, none,
  none, none, none, none, none, some w32497, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3141, some w139, none, none, some w275, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w18077, none, none, some w27058, none, none, some w2682, none, none,
  none, none, none, none, some w956, none, none, some w15490, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w29991, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, some w1008,
  none, none, some w6051, none, none, some w14845, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23496, none, none, some w23952, none,
  none, some w5792, none, none, none, none, none, none, some w515, none, none, some w17943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25715
]
private def group56_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 442991417905, 517983061345, 0, 662268381025,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  662253831490, 0, 0, 0, 0, 297982724515, 361337686435, 0, 507112688035,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 662253700900, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 490792919830, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 728085180775, 0, 0,
  0, 0, 0, 0, 0, 0, 662253806680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700456256905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728994081, 18630613553, 0, 0, 31768290081, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 17740171683, 0, 0,
  30625073571, 0, 0, 45505475091, 0, 0, 0, 0, 0,
  0, 31768290084, 0, 0, 45505450788, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45505450791, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 1166648097, 0, 0, 1985518129,
  0, 0, 2844092193, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1115182611, 0,
  0, 1917159843, 0, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844090660, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844090663
]⟩

private def group56_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592593943, group56_pathWords13, 2, [0, 2, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords13.checked 17901592593943 = true from checked_of_cells (cells := group56_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w3185, some w1543, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, some w757, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w10116, some w14, some w5803, some w275, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w289, none, none, none,
  none, none, none, some w5235, some w319, some w4572, some w3659, none, some w16, some w2682, none, none,
  none, none, some w73, some w406, some w956, some w266, some w343, some w6511, none, none, none, none,
  none, some w87, some w21, some w284, some w4610, none, none, none, none, none, none, none,
  some w96, some w23, some w6498, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, some w6051, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group56_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 442991417905, 507415927345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 662249568340, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 17823210033, 23211909921, 26379590193, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 17840834979, 22588918179, 27686963619,
  31713495459, 0, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946650708, 41390601812, 43774277716, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390598021, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390602326, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 1985518129,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group56_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592594967, group56_pathWords14, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group56_pathWords14.checked 17901592594967 = true from checked_of_cells (cells := group56_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, some w5887, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w549, some w6574, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w2259,
  some w699, some w97, some w32163, some w5102, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w30815, none, some w813, some w506,
  none, none, none, none, none, none, none, some w2094, none, some w11781, none, none,
  none, none, none, none, none, none, some w32164, none, none, none, none, none,
  none, none, none, none, none, some w32590, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, some w7318, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w986, none, none, none, some w7432, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w13254, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12473, none, some w3052,
  none, none, none, some w8460, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6392, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group56_pathWords15 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591146538610,
  662338819090, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 662336729620, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 489967622710, 0, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 728085111655, 0, 0,
  0, 0, 0, 0, 0, 0, 662338409560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701809902985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 26752865298, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256304148, 0, 0, 0, 45505458708, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45505319478, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166500626, 0, 1703518994,
  0, 0, 0, 2844091154, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703355156, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group56_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592597007, group56_pathWords15, 2, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords15.checked 17901592597007 = true from checked_of_cells (cells := group56_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w3185, some w59, none, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, some w2806, some w275, some w188,
  some w28782, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w3680, none,
  none, none, none, some w5235, none, some w4572, none, none, some w16, some w2682, none, none,
  none, none, some w73, some w406, some w956, some w407, some w28783, some w2550, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w27062, some w23, some w6498, some w2303, none, none, none, none, none, none, none, some w1355,
  some w2393, some w29994, none, none, none, none, none, none, none, none, some w28785, some w37,
  none, none, none, none, none, none, none, none, none, some w29333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, some w6051, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6053, none, none, some w5793,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25719
]
private def group56_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 442991417905, 517983327265, 0, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 26752865313, 31768290081, 36946990113,
  41396045601, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 41396176194, 0, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946736724, 41396045604, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 30674557494, 36946650198, 41390602326, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40890405735, 45505458471, 0,
  0, 0, 0, 0, 0, 0, 0, 41396151384, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863131529, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 1985518129,
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018914596, 0, 0, 2844091172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844091175
]⟩

private def group56_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592597015, group56_pathWords16, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group56_pathWords16.checked 17901592597015 = true from checked_of_cells (cells := group56_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w3185, none, some w1125, none, some w11, none, none,
  none, some w2, none, some w13327, none, some w745, none, none, none, none, none, some w19358,
  none, some w15557, none, none, none, some w0, none, none, none, none, some w7, some w30619,
  some w112, some w311, none, some w13493, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w2263, some w129, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3141, some w139, none, some w26780, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5235, none, some w4572, none, none, none, some w2682, none, none,
  none, none, none, some w406, none, none, none, some w13255, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, some w1008,
  none, some w1411, none, none, none, some w14845, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11052, none, some w7781, none, none,
  none, some w5792, none, none, none, none, none, some w12516, none, none, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11187
]
private def group56_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 442991417905, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 442711508290, 0, 591146739010,
  0, 0, 0, 0, 0, 283860371875, 0, 442688178595, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436100863780,
  508292641060, 591147398740, 0, 728087597860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 662249429110, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728994081, 18630613553, 0, 27256304241, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 0, 45505475091, 0, 0, 0, 0, 0,
  27256303908, 0, 0, 0, 45505474852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 1166648097, 0, 1703519009, 0,
  0, 0, 2844092193, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1108838819, 0,
  1736786451, 0, 0, 0, 2844082707, 0, 0, 0, 0,
  0, 1703351076, 0, 0, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736202838
]⟩

private def group56_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592625687, group56_pathWords17, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords17.checked 17901592625687 = true from checked_of_cells (cells := group56_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w2002, some w2907, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w6982, some w2834, some w473, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, some w7023, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w10144, some w275, some w1902,
  some w418, some w2153, none, none, some w17, some w51, some w15, some w9229, some w289, some w246, some w1091, some w2173,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w8572, some w13256, none, none, none, none,
  none, some w239, some w86, none, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, some w2606, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3052,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14756
]
private def group56_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 443364693025, 508292641345, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 443364693010, 508292641090, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 728087605780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27256304193, 31768290081, 36947060033,
  41397146657, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27256303938, 31768290066,
  36947060034, 41397146642, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 40892838420, 45505475348, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1703518994,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736019574
]⟩

private def group56_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592658463, group56_pathWords18, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group56_pathWords18.checked 17901592658463 = true from checked_of_cells (cells := group56_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w12862, some w275, some w1586,
  some w418, some w2153, none, none, some w17, some w51, some w15, some w5533, some w289, some w246, none, some w2173,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, some w1388, some w2679, some w3690, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7779, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group56_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27710293281, 31768290081, 36947060001,
  41397146657, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27710293314, 31768290066,
  36947060034, 0, 45505475346, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36947060004, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703358756, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group56_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592658583, group56_pathWords19, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group56_pathWords19.checked 17901592658583 = true from checked_of_cells (cells := group56_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w6573, some w4441, none, none,
  some w26, some w2, some w698, some w6982, some w793, some w473, some w7007, some w50, none, none, none, none,
  some w609, none, some w6989, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w32181, some w7023, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w30834, none, some w32180, some w457,
  none, none, none, none, none, none, none, some w39, none, some w6599, none, none,
  none, none, none, none, none, none, some w32172, none, none, none, none, none,
  none, none, none, none, none, some w32597, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w10135, some w275, some w1067,
  some w28799, some w2153, none, none, none, some w51, some w15, none, some w289, some w1273, some w1091, some w2173,
  none, none, none, some w8471, none, some w9225, none, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, some w5020, some w8572, some w29350, none, none, none, none,
  none, some w239, some w86, none, some w5852, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w29348, none, none, none, none, none, none, none, some w268,
  some w7394, some w15491, none, none, none, none, none, none, none, none, some w337, some w29341,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24684, some w2874, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662270608705,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 443364693010, 517982995810, 591152960530,
  662251603810, 728121033010, 0, 0, 0, 0, 361086028195, 0, 507364346275,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662356451860, 728087605780, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 496765321510, 0, 662356443430, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662354138200, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702061561225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 26368116033, 31768290081, 36946732353,
  41397278241, 45505475361, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  36946658658, 41397146642, 45505475346, 0, 0, 0, 17488513443, 0, 26328009123,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36947059220, 40892838420, 43881161236, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41397133637, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43881152806, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40890348135, 45505454391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43878847576,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2555646758, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592660495, group56_pathWords20, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group56_pathWords20.checked 17901592660495 = true from checked_of_cells (cells := group56_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, some w59, some w107, some w695, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w2806, some w275, some w188,
  some w1483, some w2153, none, none, some w17, some w51, some w15, some w5533, some w289, some w246, some w3680, some w2173,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w2679, some w2550, none, none, none, none,
  none, some w87, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w2303, none, none, none, none, none, none, none, some w115,
  some w2393, some w2606, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w5497, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12607, some w11230, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group56_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 517983327265, 591152960545, 662338819105,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 26752865313, 31768290081, 36946990113,
  40923190305, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27710293314, 31768290066,
  36947060034, 41396176194, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40892838180, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40890405735, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2555802401, 2844091169, 0, 0, 0, 0, 0, 0,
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

private def group56_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592662551, group56_pathWords21, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group56_pathWords21.checked 17901592662551 = true from checked_of_cells (cells := group56_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, none, some w6982, none, some w473, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w30620,
  some w699, some w97, none, some w7023, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w2698, some w813, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w18107, some w14, some w18297, some w275, some w1902,
  some w1299, some w2153, none, none, none, some w51, some w15, none, some w289, none, some w1091, some w2173,
  none, none, none, none, some w767, none, some w6462, none, some w123, some w2682, none, none,
  none, none, some w26551, some w986, some w2148, some w407, some w8572, some w5299, none, none, none, none,
  none, some w239, some w86, some w4166, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w28792, some w114,
  none, none, none, none, none, none, none, none, none, some w29339, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11085, none, none, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12676
]
private def group56_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 443364693010, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436100887060,
  508292641300, 591146415700, 0, 728087605780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 662265157750, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18666370849, 23211909921, 27256305441, 31768290081, 36947060033,
  41391973697, 45505475361, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  0, 41397146642, 45505475346, 0, 0, 0, 0, 22567946659, 0,
  30622976419, 0, 40926265635, 45505475091, 0, 0, 0, 0, 23784026644,
  27256304148, 31768290068, 36946736724, 40892838420, 45505475092, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41396868184, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43874600329, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703358996, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2742162518
]⟩

private def group56_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592723983, group56_pathWords22, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group56_pathWords22.checked 17901592723983 = true from checked_of_cells (cells := group56_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w18107, some w14, some w18297, some w275, none,
  some w418, some w2153, none, none, some w17, some w51, some w15, some w5533, some w289, some w246, none, some w2173,
  none, none, none, some w5235, none, some w4572, none, none, some w16, some w2682, none, none,
  none, none, some w73, some w406, some w956, some w407, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7779, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group56_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18666370849, 23211909921, 27256305441, 31768290081, 0,
  41397146657, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27710293314, 31768290066,
  36947060034, 0, 45505475346, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946736724, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703358756, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group56_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592723991, group56_pathWords23, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group56_pathWords23.checked 17901592723991 = true from checked_of_cells (cells := group56_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, none, none, some w11, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, some w4032, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, some w559, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w6097, some w202, some w7326, some w2254, none,
  some w79, some w41, none, none, some w17, some w3969, some w203, some w4996, some w2253, none, none, none,
  none, none, none, some w522, none, some w26816, none, none, some w16, some w6188, none, none,
  none, none, some w73, some w406, some w956, some w7378, some w7401, none, none, none, none, none,
  none, some w146, some w21, some w1066, some w896, none, none, none, none, none, none, none,
  some w159, some w23, some w13130, some w10314, none, none, none, none, none, none, none, some w5275,
  some w35, none, none, none, none, none, none, none, none, none, some w5034, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, some w2661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, some w2143, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group56_pathWords24 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 0, 0,
  728121033265, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 591146407540, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 662249437270, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 19165387313, 22675039009, 27721767473, 31231419169, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 19165387314, 22675038994, 27721767474, 31231419154,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 27718420899,
  0, 0, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946728564, 41390593652, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41391781974, 43774146646, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 2309165654, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639
]⟩

private def group56_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592789655, group56_pathWords24, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group56_pathWords24.checked 17901592789655 = true from checked_of_cells (cells := group56_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w383, none, some w387, none, some w499, none, none, none, none,
  some w26, some w382, none, some w386, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w2259,
  some w699, some w97, none, some w5102, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w905, some w5356, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w5355, none, none, none, none, none,
  none, none, none, none, none, some w5631, none, none, none, none, none, none,
  none, none, none, none, none, some w17992, some w18071, some w6097, some w202, some w7326, some w2254, none,
  some w1299, some w29989, none, none, none, some w3969, some w203, some w4996, some w2253, none, some w124, some w88,
  none, none, none, none, some w767, none, some w6462, none, some w123, some w19296, none, none,
  none, none, some w201, some w986, some w2148, some w407, some w7938, some w5299, none, none, none, none,
  none, some w239, some w86, some w1692, some w1948, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w18945, some w7974,
  none, none, none, none, none, none, none, none, none, some w19066, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6392, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11178
]
private def group56_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 306646197025, 0, 443548279585, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 306646197010, 0, 443548279570, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 662265165910, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265165400, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637996425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10541898289, 15728985889, 19165387313, 22675039009, 27721767473, 31231419169, 0,
  41391973697, 45505344049, 0, 0, 0, 19165387314, 22675038994, 27721767474, 31231419154,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  30622976419, 0, 40926265635, 45505344019, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946736724, 40892834580, 45505475092, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 41391572837, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601304, 43789874776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774330249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703355156, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735895638
]⟩

private def group56_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592855055, group56_pathWords25, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group56_pathWords25.checked 17901592855055 = true from checked_of_cells (cells := group56_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, none, none, some w11, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, some w559, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w17992, some w18071, some w6097, some w202, some w7326, some w2254, none,
  some w79, some w41, none, none, some w17, some w3969, some w203, some w4996, some w2253, none, none, none,
  none, none, none, some w5235, none, some w4572, none, none, some w16, some w19296, none, none,
  none, none, some w73, some w406, some w956, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w1692, some w896, none, none, none, none, none, none, none,
  some w96, some w23, some w4611, some w10314, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w18945, some w3854,
  none, none, none, none, none, none, none, none, none, some w19066, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, some w24442, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12532, some w1140, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group56_pathWords26 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 0, 0,
  728121033265, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249437270, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10541898289, 15728985889, 19165387313, 22675039009, 27721767473, 31231419169, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 19165387314, 22675038994, 27721767474, 31231419154,
  0, 0, 0, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 40926265875, 45505344019, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390601302, 43774146646, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601304, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774330249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 2309165684, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1916442710, 2309170262, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639
]⟩

private def group56_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592855063, group56_pathWords26, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group56_pathWords26.checked 17901592855063 = true from checked_of_cells (cells := group56_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, some w1543, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, some w5080, some w757, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25828, some w414, some w274, some w14, some w1971, some w275, none,
  some w79, some w41, none, none, some w17, some w273, some w15, some w2168, some w289, none, none, none,
  none, none, none, some w26130, some w319, some w8484, some w3659, none, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, some w266, some w10289, some w6511, none, none, none, none,
  none, some w87, some w21, some w6483, some w4610, none, none, none, none, none, none, none,
  some w27135, some w23, some w1250, some w1069, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w28694, some w37,
  none, none, none, none, none, none, none, none, none, some w29121, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, none, some w7797, some w3381, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811
]
private def group56_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 507415927345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 591146411860, 662249568340, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10323794481, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 0, 0, 0, 0, 0, 17825106339, 22588918179, 26379520419,
  31713495459, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 36946650708, 41390597972, 43774277716, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650741, 41390598021, 0, 0, 0, 0,
  0, 0, 0, 31551271206, 36946650198, 41390589302, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774277001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 0, 2309170772, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832
]⟩

private def group56_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901593053719, group56_pathWords27, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group56_pathWords27.checked 17901593053719 = true from checked_of_cells (cells := group56_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, some w129, some w4442,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, none, some w1971, some w275, none,
  none, some w4185, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, some w2538, none, none, some w2550, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, none, some w2303, none, none, none, none, none, none, none, none,
  none, some w4183, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, some w1411, some w9116, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w6053, none, none, some w5793,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17450, none, none, some w11230, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group56_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 0, 27741758241, 31768290081, 0,
  0, 45507502881, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 31551271204, 0, 0, 45505458468, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 1703519009, 1971954465,
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2018914596, 0, 0, 2844091172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2018779446, 0, 0, 2844082742, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group56_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901593055767, group56_pathWords28, 2, [0, 3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords28.checked 17901593055767 = true from checked_of_cells (cells := group56_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w7448,
  some w699, some w97, none, some w5102, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w274, some w14, some w1971, some w275, some w6932,
  some w1299, some w7994, none, none, some w1477, some w273, some w15, some w2168, some w289, some w5558, some w124, some w88,
  none, none, none, some w18073, some w767, none, some w6462, none, some w123, some w2682, none, none,
  none, none, some w1582, some w986, some w12898, some w407, some w7938, some w5299, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w1552,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w2897, some w114,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6392, none, none, none, some w17947,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8441
]
private def group56_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 443868131860,
  508292641300, 591146415700, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18648507169, 23211909921, 27741758241, 31768290081, 36946736449,
  41391973697, 45505475121, 0, 0, 15729120274, 18648507154, 23211909906, 27741758226, 31768290066,
  36946658674, 40926265650, 45507564562, 0, 0, 0, 17489562019, 22567946659, 0,
  30622976419, 0, 40926265635, 45505475091, 0, 0, 0, 0, 23498207764,
  27256304148, 31551271444, 36946736724, 40892834580, 45505475092, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703355156, 0, 0, 0, 2844094996, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735896662
]⟩

private def group56_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901593117199, group56_pathWords29, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group56_pathWords29.checked 17901593117199 = true from checked_of_cells (cells := group56_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w3185, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w414, some w274, some w14, some w1971, some w275, none,
  some w79, some w41, none, none, some w17, some w273, some w15, some w2168, some w289, none, none, none,
  none, none, none, some w5235, none, some w4572, none, none, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, none, none, none, none, none, none, none, none,
  some w96, some w23, some w6498, some w1069, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, some w5494, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12532, some w1140, none, none, none, none, none, none,
  none, none, none, some w5216
]
private def group56_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 442991417905, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 0, 0, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390602326, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1916442710, 2309170262, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263
]⟩

private def group56_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901593117207, group56_pathWords30, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group56_pathWords30.checked 17901593117207 = true from checked_of_cells (cells := group56_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w275, some w2212,
  some w418, some w2153, none, none, some w17, some w273, some w15, some w2168, some w289, some w246, none, some w2173,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, some w2679, some w10364, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w11232, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7779, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group56_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 36947055649,
  41397146657, 45505475361, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  36947060034, 0, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 40892838180, 45505524004, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2844095265, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703358756, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group56_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901593182743, group56_pathWords31, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group56_pathWords31.checked 17901593182743 = true from checked_of_cells (cells := group56_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w143, none, some w443, some w11, none, none,
  some w26, some w2, some w285, none, some w2834, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w4205, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w32063, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w483, some w275, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w9229, some w289, none, some w124, some w88,
  none, none, none, none, none, some w755, some w248, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w8597, none, none, none, none, none, none,
  some w232, some w90, some w28697, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508292641090, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251406695, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27181750833, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27256303938, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763630499, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43776116581, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390712918, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596721695, group56_pathWords32, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group56_pathWords32.checked 17901596721695 = true from checked_of_cells (cells := group56_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w9436, none, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w5086, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w32135, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2668, some w275, none,
  some w80, some w2764, none, none, none, some w51, some w15, some w10145, some w289, none, some w85, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w8609, none, none, none, none, none, none,
  some w232, some w90, some w28759, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508292641810, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662298592615, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27182929953, 31768290081, 0,
  40926266145, 43827755041, 0, 0, 0, 18630613554, 23211909906, 27256304658, 31768290066,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43823302501, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41393662038, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596721711, group56_pathWords33, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group56_pathWords33.checked 17901596721711 = true from checked_of_cells (cells := group56_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w699, none, some w3006, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, some w275, none,
  some w8586, some w1204, none, none, some w436, some w51, some w15, some w1224, some w289, none, some w124, some w88,
  none, none, none, some w4985, none, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w584, some w4822, none, none, none, none,
  none, some w400, some w86, none, some w282, none, none, none, none, none, none, none,
  some w479, some w90, some w4371, some w1055, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, some w11034, none, some w1008,
  none, none, none, none, some w17710, none, none, none, none, some w2064, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24820
]
private def group56_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508292641300, 0, 662272697620, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 31768290081, 0,
  41392043601, 43797407041, 0, 0, 15729124626, 18630613554, 23211909906, 27180378498, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 17538976163, 0, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 41392043604, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391577206, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312257, 0, 1166648097, 0, 0, 0,
  0, 2587002177, 0, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587002132
]⟩

private def group56_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596721743, group56_pathWords34, 3, [0, 1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group56_pathWords34.checked 17901596721743 = true from checked_of_cells (cells := group56_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w112, none, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w483, some w275, none,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w289, none, some w4613, some w1132,
  none, none, none, none, none, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w73, some w406, some w956, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w282, none, none, none, none, none, none, none,
  some w479, some w23, some w4371, some w6172, none, none, none, none, none, none, none, some w662,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, some w6051, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11091, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850
]
private def group56_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508292641060, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27181750833, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31768290066,
  0, 41390794626, 45507563826, 0, 0, 0, 0, 0, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41391577206, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 1985518129,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736774436, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094
]⟩

private def group56_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596721751, group56_pathWords35, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group56_pathWords35.checked 17901596721751 = true from checked_of_cells (cells := group56_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, none, some w600, some w624, none, some w527, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w109,
  some w699, none, some w62, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w5353, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w275, none,
  none, some w1037, none, none, none, some w51, some w15, some w1224, some w289, none, some w124, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w176, none, none,
  none, none, some w201, some w986, some w2148, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w282, none, none, none, none, none, none, none,
  some w159, some w90, some w2151, some w1055, none, none, none, none, none, none, none, some w200,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, none,
  none, none, some w398, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w9187,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group56_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508292641300, 0, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31768290081, 0,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180378498, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41390594166, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 2557891602, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2844074772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group56_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596721807, group56_pathWords36, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group56_pathWords36.checked 17901596721807 = true from checked_of_cells (cells := group56_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, none, some w9435, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w32123, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w275, none,
  none, some w1204, none, none, none, some w10113, some w15, some w8482, some w289, none, some w124, some w88,
  none, none, none, some w2534, some w5242, some w755, some w27153, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, some w1109, some w28751, some w11611, none, none, none, none,
  none, some w239, some w86, none, some w282, some w5290, none, none, none, none, none, none,
  some w232, some w90, some w28749, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w29252, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 507147491890, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272557415, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 31768290081, 0,
  0, 43797407041, 0, 0, 0, 17554774578, 23211909906, 26111154738, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  31696718243, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946712148, 41392035348, 45502109268, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43797406021, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41392034838, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43797266791, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596722703, group56_pathWords37, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group56_pathWords37.checked 17901596722703 = true from checked_of_cells (cells := group56_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w143, none, some w13427, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w13424, none, none, none, none, none,
  some w1252, none, some w13336, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, none, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w3569, some w13492, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, some w275, none,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w15287, some w15487, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8382, none, some w6051, none, some w193, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w4317, some w17930, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17651, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group56_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508218087985, 0, 662268381025,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  662253831490, 0, 0, 0, 0, 0, 361337686435, 0, 507112688035,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 728085180775, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40890413415, 45505323367, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1411947057, 0, 1985518129,
  0, 2557891617, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874757, 2843881829, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555650407, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group56_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596722711, group56_pathWords38, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords38.checked 17901596722711 = true from checked_of_cells (cells := group56_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w7007, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, some w4638, none,
  none, some w800, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w32067, some w6599, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6092, some w2803, some w14, some w10135, some w275, some w1067,
  none, some w1204, none, none, none, some w51, some w15, some w1224, some w289, some w1273, some w124, some w88,
  none, none, none, some w8471, none, some w755, none, none, some w123, some w5872, none, none,
  none, none, some w6101, some w986, some w5538, some w266, some w584, some w11623, none, none, none, none,
  none, some w6900, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w28699, some w9407, none, none, none, none, none, none, none, some w268,
  some w7394, some w10362, none, none, none, none, none, none, none, none, some w5849, some w114,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11149, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662251603810, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251602535, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728796993, 18625370673, 23211909921, 26368116033, 31768290081, 36946732353,
  0, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27180378498, 31768290066,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488513443, 0, 27180304803,
  0, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23128023828,
  27256304148, 31717958420, 36946650708, 41392043604, 45505454868, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725158, 45505319718, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40890348135, 45505319527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555646567, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596723727, group56_pathWords39, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group56_pathWords39.checked 17901596723727 = true from checked_of_cells (cells := group56_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w422, none, some w6574, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w11781, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w1519, some w14, none, some w275, none,
  some w15340, some w5594, none, none, none, some w51, some w15, some w7318, some w289, some w607, some w124, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w5244, some w986, some w4340, none, some w28780, some w7432, none, none, none, none,
  none, some w6107, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w13254, none, none, none, none, none, none, none, some w268,
  some w13096, some w9408, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17650, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 0,
  662338819090, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728085111655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18626549793, 23211909921, 0, 31768290081, 0,
  41396176193, 45502129473, 0, 0, 0, 18630613554, 23211909906, 26752865298, 31768290066,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23146889748,
  27256304148, 31736824340, 0, 41396044308, 45505458708, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 45505319478, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40890344295, 45505319783, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555646823, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596725775, group56_pathWords40, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group56_pathWords40.checked 17901596725775 = true from checked_of_cells (cells := group56_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w13328, some w624, none, some w527, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w13325,
  some w699, some w311, some w32124, some w2134, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12749, some w130, some w139, some w14, none, some w275, none,
  some w28752, some w1204, none, none, some w10111, some w51, some w15, some w1224, some w289, none, some w124, some w88,
  none, none, none, some w26118, some w2209, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, some w1820, some w928, some w29253, none, none, none, none,
  none, some w239, some w86, some w958, some w4177, some w8631, none, none, none, none, none, none,
  some w232, some w90, some w13128, some w1055, none, none, none, none, none, none, none, some w268,
  some w28750, some w1144, none, none, none, none, none, none, none, none, some w10291, some w114,
  none, none, none, none, none, none, none, none, none, some w9381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8437, some w17945,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 442722982450, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442687461460,
  508292641300, 591147398740, 662272567060, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572996721, 15729124673, 18630613553, 23211909921, 0, 31768290081, 0,
  41392035441, 43797407041, 0, 0, 15728994066, 18630613554, 23211909906, 27180378498, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 17572399523, 23204104611, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946671188, 41391584852, 43797276436, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712421, 41392042309, 45502109541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391585366, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41392034839, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41391584856, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587002644, 2844092180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596754447, group56_pathWords41, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group56_pathWords41.checked 17901596754447 = true from checked_of_cells (cells := group56_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w143, some w1125, none, some w11, none, none,
  none, some w2, none, some w13327, none, some w745, none, none, none, none, none, some w1369,
  none, some w15557, none, none, none, some w0, none, none, none, none, some w7, some w13325,
  some w112, some w311, some w32087, some w13493, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, some w12749, none, some w139, some w14, some w483, some w275, none,
  some w79, some w41, none, none, some w10111, some w51, some w15, none, some w289, none, some w1694, some w19297,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w29998, none, none,
  none, none, some w73, some w406, some w956, some w1820, some w15288, some w13255, none, none, none, none,
  none, some w87, some w21, some w958, some w5570, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w19295, none, none, none, none, none, none, none, none, some w10291, some w3413,
  none, none, none, none, none, none, none, none, none, some w9381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12516, none, none, some w17653, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w12658, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group56_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 442711508290, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 442688178595, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442687461460,
  508292641060, 591147398740, 662254802980, 728087597860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572996721, 0, 18630613553, 23211909921, 27181750833, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15728994066, 18630613554, 23211909906, 0, 31768290066,
  0, 41390925122, 45505474866, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45505474851, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946671188, 40892830500, 45505474852, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505323799, 0,
  0, 0, 0, 0, 0, 0, 0, 41391584856, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703351076, 0, 0, 2555801892, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2736879702, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group56_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596754455, group56_pathWords42, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group56_pathWords42.checked 17901596754455 = true from checked_of_cells (cells := group56_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w3185, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, some w483, some w275, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w289, none, none, none,
  none, none, none, some w1419, none, some w4572, some w248, none, some w16, some w2682, none, none,
  none, none, some w73, some w406, some w956, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w284, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w6498, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, some w6051, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12532
]
private def group56_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 442991417905, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 27181750833, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 18630216099, 0, 27686963619,
  31763630499, 0, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390602326, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 1985518129,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1916442710
]⟩

private def group56_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596787223, group56_pathWords43, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group56_pathWords43.checked 17901596787223 = true from checked_of_cells (cells := group56_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, some w6982, some w624, some w473, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w32174, some w7023, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w26813, some w275, some w1902,
  some w28796, some w2153, none, none, none, some w51, some w15, some w1224, some w289, none, some w1091, some w2173,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w8572, some w29345, none, none, none, none,
  none, some w239, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w113, some w19293, none, none, none, none, none, none, none, none, some w337, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords44 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 443364693010, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662354362900, 728087605780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27710293313, 31768290081, 36947060033,
  41397147681, 45505475361, 0, 0, 0, 18630613554, 23211909906, 27180378498, 31768290066,
  0, 41397146642, 45505475346, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 40892838420, 43879072276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45505319479, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901596852751, group56_pathWords44, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group56_pathWords44.checked 17901596852751 = true from checked_of_cells (cells := group56_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w8018, some w624, none, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w7448,
  some w699, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w813, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w1971, some w275, none,
  some w18967, some w1204, none, none, some w1477, some w273, some w15, some w2168, some w289, none, some w124, some w88,
  none, none, none, none, none, some w755, some w11345, none, some w123, some w93, none, none,
  none, none, some w1582, some w986, some w12898, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w2025, some w1055, none, none, none, none, none, none, none, some w1552,
  some w113, some w8630, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 443792206210, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 443868131860,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157750, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27741758241, 31768290081, 0,
  41392043329, 43797407041, 0, 0, 15729120274, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31475272099, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27256304148, 31551271444, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390606166, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45502108759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901597245967, group56_pathWords45, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group56_pathWords45.checked 17901597245967 = true from checked_of_cells (cells := group56_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w598, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w483, some w275, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w289, none, none, some w2026,
  none, none, none, none, none, some w2167, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w2986, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, none, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group56_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27181750833, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 0, 43780629826, 0, 0, 0, 0, 0, 27181287843,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2735883657
]⟩

private def group56_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901598818839, group56_pathWords46, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords46.checked 17901598818839 = true from checked_of_cells (cells := group56_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w6573, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w354, some w50, none, none, none, none,
  some w609, none, some w6989, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w757, none, none, none, none, none, none, some w31, none, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w32191, some w6599, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w10135, some w275, some w1067,
  some w2344, some w5875, none, none, none, some w51, some w15, none, some w289, some w1273, some w124, some w771,
  none, none, none, some w8471, none, some w9225, none, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, some w266, some w28808, some w11623, none, none, none, none,
  none, some w239, some w86, none, some w1288, some w5042, none, none, none, none, none, none,
  some w232, some w90, some w28806, some w9407, none, none, none, none, none, none, none, some w268,
  some w7394, some w29362, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11149, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662270608705,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 507364346275,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662369997415, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 26368116033, 31768290081, 36946732353,
  41398265153, 45503112513, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  36946658658, 40926265650, 43896951826, 0, 0, 0, 17488513443, 0, 26328009123,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946650708, 41398133268, 45505454868, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926064965, 43896938821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41398124838, 45505319718, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40890348135, 43894706791, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555646567, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901600918031, group56_pathWords47, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group56_pathWords47.checked 17901600918031 = true from checked_of_cells (cells := group56_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w636, none, some w549, some w354, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w2259,
  some w699, some w97, some w32192, some w5102, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, none, some w275, none,
  some w13143, some w7994, none, none, none, some w51, some w15, none, some w289, none, some w124, some w771,
  none, none, none, none, some w767, none, some w6462, none, some w123, some w2682, none, none,
  none, none, some w201, some w986, some w2148, some w407, some w7938, some w29363, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w268,
  some w28807, some w6968, none, none, none, none, none, none, none, none, some w2897, some w114,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6392, none, none, some w17654, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515, some w3966, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 662370152980, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 0, 31768290081, 0,
  41398134561, 45505475121, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 22567946659, 0,
  30622976419, 0, 40926265635, 45505475091, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946736724, 40892834580, 43894862356, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41398124839, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703355156, 0, 0, 2555802132, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553418838, 2843939926, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901600981519, group56_pathWords48, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group56_pathWords48.checked 17901600981519 = true from checked_of_cells (cells := group56_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w354, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w275, none,
  some w2344, some w1204, none, none, none, some w51, some w15, some w1224, some w289, none, some w124, some w771,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9120, none, some w398, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 31768290081, 0,
  41398265153, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27180378498, 31768290066,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985518130, 0, 2557891602, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901605110287, group56_pathWords49, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group56_pathWords49.checked 17901605110287 = true from checked_of_cells (cells := group56_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w3439, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, some w2617, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w245, some w275, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w289, none, none, none,
  none, none, none, some w522, none, none, some w7338, none, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, none, some w8584, some w7415, none, none, none, none,
  none, some w146, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w159, some w23, some w4608, some w8596, none, none, none, none, none, none, none, some w200,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, none, some w24787, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group56_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27188110113, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  31761664419, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 41391843204, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390590038, 43774199926, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 0, 2586912132, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group56_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901609304727, group56_pathWords50, 3, [3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group56_pathWords50.checked 17901609304727 = true from checked_of_cells (cells := group56_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w132, none, some w2466, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w245, some w275, none,
  some w79, some w141, none, none, some w17, some w51, some w15, some w258, some w289, none, some w6947, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w3297, none, none, none, none, none, none, none, some w115,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24038, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11148, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group56_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27188110113, 31768290081, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 41395058754, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985495601,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554475879, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group56_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901609304855, group56_pathWords51, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group56_pathWords51.checked 17901609304855 = true from checked_of_cells (cells := group56_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w6573, none, none, none,
  some w26, some w2, some w698, none, some w131, none, some w7007, some w50, none, none, none, none,
  some w609, none, some w6989, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w757, none, none, none, none, none, none, some w31, some w2455, none,
  some w2226, some w800, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w5908, some w6599, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w289, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7394, some w10362, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  some w17427, none, some w398, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w4545, some w17788, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11149, some w12725, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9157
]
private def group56_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662270608705,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508224447250, 0,
  662251603810, 728121033010, 0, 0, 0, 0, 361086028195, 0, 507364346275,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690800965, 507363629125, 0, 662249568325, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40890348135, 45505319527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  1985495346, 0, 2557891602, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557878597, 2737207365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555646567, 2844004967,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737198217
]⟩

private def group56_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901609306639, group56_pathWords52, 2, [1, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords52.checked 17901609306639 = true from checked_of_cells (cells := group56_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w10116, some w14, some w245, some w275, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w289, none, none, none,
  none, none, none, none, some w319, none, some w3659, none, some w16, some w3298, none, none,
  none, none, some w73, some w406, some w956, some w266, some w6946, some w6511, none, none, none, none,
  none, some w87, some w21, none, some w5850, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17342, some w1139, none, some w24784, none, none, none,
  none, none, none, none, some w2326, none, some w612, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group56_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 17823210033, 23211909921, 27188110113, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  31713495459, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946650708, 41391913044, 43774277716, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1648007237, 2023371333, 0, 2586911877, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group56_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901609306647, group56_pathWords53, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group56_pathWords53.checked 17901609306647 = true from checked_of_cells (cells := group56_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w695, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w245, some w275, some w188,
  some w28781, some w1750, none, none, some w17, some w51, some w15, some w258, some w289, none, some w3680, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, some w2550, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w2303, none, none, none, none, none, none, none, some w115,
  some w2393, some w1796, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3955, none, some w4544, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8426, some w9186, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group56_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27188110113, 31768290081, 36946990113,
  41396044833, 45504357153, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 41396176194, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40890405735, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813281,
  0, 2554684193, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554467175, 2844009319,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group56_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901609308695, group56_pathWords54, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group56_pathWords54.checked 17901609308695 = true from checked_of_cells (cells := group56_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, some w5887, some w132, some w499, some w32113, some w4440, none, none,
  some w26, some w2, none, some w636, some w131, some w549, some w32075, some w50, none, none, none, some w4393,
  some w5056, some w4840, none, none, none, some w3330, none, none, none, none, some w27, some w2259,
  some w699, some w97, some w19789, some w5102, none, none, none, none, none, some w31, none, none,
  some w650, some w6231, none, none, none, none, none, none, some w34, none, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, some w5908, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, none, some w2080, some w929, none, none, none, none, none, none,
  none, none, some w774, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23863, none, none, some w12613, some w4979, none, none,
  none, none, none, none, none, none, some w1165, some w11190, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords55 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 442979943745, 508224447265, 591147787585, 662271580225,
  728069730865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508224447250, 591146538610,
  662251787890, 728121033010, 0, 0, 0, 279833840035, 371281136035, 442939836835, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 662249629060, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 0, 41390602309, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 0, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730352261, 0, 0, 2557620549, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2737275990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901609370127, group56_pathWords55, 2, [4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords55.checked 17901609370127 = true from checked_of_cells (cells := group56_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w3185, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, some w19789, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, some w2617, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, some w245, some w275, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w289, none, none, none,
  none, none, none, some w5235, some w3057, some w4572, none, none, some w16, some w2682, none, none,
  none, none, some w73, some w406, some w956, some w407, some w343, some w29130, none, none, none, none,
  none, some w87, some w21, some w284, some w2080, some w734, none, none, none, none, none, none,
  some w96, some w23, some w5571, some w3547, none, none, none, none, none, none, none, some w115,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14532, some w3953, none, none, none, none,
  none, none, none, none, none, some w23865
]
private def group56_pathWords56 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 442991417905, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 662249629060, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 27188110113, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 0, 0, 0, 0, 0, 17840834979, 23205284259, 27686963619,
  0, 0, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946736724, 41390601812, 43774338436, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390602309, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1486500132, 1703519012, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730390405
]⟩

private def group56_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901609370135, group56_pathWords56, 3, [3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group56_pathWords56.checked 17901609370135 = true from checked_of_cells (cells := group56_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w2002, some w132, some w107, some w32175, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, some w2617, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w245, none, none,
  some w2023, some w2153, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, some w3408, some w189, none, none, none, none, none, none,
  none, none, some w181, some w523, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, some w4966, none, none, some w5497, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6048, none, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, some w612, some w25032, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group56_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 443364693025, 508224447265, 591152960545, 662354363425,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27188110113, 0, 0,
  40874963745, 45505475361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 1699246881, 0,
  0, 2555802401, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731893317, 0, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2735884374, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group56_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901609435671, group56_pathWords57, 2, [0, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group56_pathWords57.checked 17901609435671 = true from checked_of_cells (cells := group56_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, none, none, some w131, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w275, none,
  none, some w1204, none, none, none, some w51, some w15, some w258, some w289, none, some w124, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group56_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31768290081, 0,
  0, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group56_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901613498895, group56_pathWords58, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group56_pathWords58.checked 17901613498895 = true from checked_of_cells (cells := group56_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w245, some w275, none,
  some w79, some w283, none, none, some w17, some w51, some w15, some w258, some w289, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, none, some w193, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group56_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27188110113, 31768290081, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  0, 2557891617, 2844082737, 0, 0, 0, 0, 0, 0,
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

private def group56_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901617693207, group56_pathWords59, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group56_pathWords59.checked 17901617693207 = true from checked_of_cells (cells := group56_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w15587, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w1113, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, some w14, some w448, some w5817, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7250,
  some w1640, some w149, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, some w4967, some w515, none, none, none,
  none, none, none, none, none, some w8397, some w2282, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group56_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 509115319585, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 23211909921, 27793175585, 31819707425, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164483121, 1451860769, 1737073441, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 1754935588, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935589, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group56_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626081975, group56_pathWords60, 2, [0, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group56_pathWords60.checked 17901626081975 = true from checked_of_cells (cells := group56_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w30971, none, none, some w11, none, none,
  none, some w2, none, some w661, some w30970, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w8030, none, none, some w667, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, none, some w342, none, some w26975, some w1690, none,
  none, none, none, none, none, some w349, none, some w26974, some w1413, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, some w484, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w479, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23325, none, some w7250,
  none, some w149, some w850, none, none, none, none, none, none, some w6044, none, some w312,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4967, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850
]
private def group56_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 509115311185, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 509115307330, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  509115310420, 0, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 0, 18631729953, 0, 28078974033, 32373941329, 0,
  0, 0, 0, 0, 0, 18631729938, 0, 28078970178, 32373937474,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312529, 0, 1164483121, 0, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 1164483122, 0, 1737073426,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1754935588, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094
]⟩

private def group56_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626081879, group56_pathWords61, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group56_pathWords61.checked 17901626081879 = true from checked_of_cells (cells := group56_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, none,
  some w79, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, some w522, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7250,
  none, some w149, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4967, some w5774, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group56_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164483121, 0, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1754935588, 2019897636, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group56_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626082199, group56_pathWords62, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group56_pathWords62.checked 17901626082199 = true from checked_of_cells (cells := group56_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group56_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w448, some w5817, some w1286,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w1387, none, some w85, some w1358,
  none, none, none, none, some w319, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, none, some w1196, none, none, none, none,
  none, some w671, some w21, none, some w1182, some w19299, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17247,
  some w1640, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group56_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175585, 31819707425, 36946859553,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373949794,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926057285, 45506237253, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183393, 1451860769, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group56_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626083895, group56_pathWords63, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group56_pathWords63.checked 17901626083895 = true from checked_of_cells (cells := group56_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch8 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group56_seed0, group56_seed1, group56_seed2, group56_seed3, group56_seed4, group56_seed5, group56_seed6, group56_seed7, group56_seed8, group56_seed9, group56_seed10, group56_seed11, group56_seed12, group56_seed13, group56_seed14, group56_seed15, group56_seed16, group56_seed17, group56_seed18, group56_seed19, group56_seed20, group56_seed21, group56_seed22, group56_seed23, group56_seed24, group56_seed25, group56_seed26, group56_seed27, group56_seed28, group56_seed29, group56_seed30, group56_seed31, group56_seed32, group56_seed33, group56_seed34, group56_seed35, group56_seed36, group56_seed37, group56_seed38, group56_seed39, group56_seed40, group56_seed41, group56_seed42, group56_seed43, group56_seed44, group56_seed45, group56_seed46, group56_seed47, group56_seed48, group56_seed49, group56_seed50, group56_seed51, group56_seed52, group56_seed53, group56_seed54, group56_seed55, group56_seed56, group56_seed57, group56_seed58, group56_seed59, group56_seed60, group56_seed61, group56_seed62, group56_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group57_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, none, none, some w5382, none, none, none, none, none, some w31, some w944, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, some w349, some w15, none, none, none, none, some w88,
  none, none, none, some w26156, some w8476, none, none, none, none, some w93, none, none,
  none, none, some w1687, none, none, none, none, some w1451, none, none, none, none,
  none, none, none, none, none, some w2304, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9961, some w6044, some w4310, none,
  none, none, none, some w4324, none, none, none, some w23481, some w23632, none, none, none,
  none, some w2115, none, none, none, none, some w9107, none, none, none, none, some w5514,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group57_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 0, 0, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 18541349283, 22567881123, 0,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 23229772308,
  0, 0, 0, 0, 45507552020, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983065874, 1164483122, 1451860754, 0,
  0, 0, 0, 2844152850, 0, 0, 0, 1093044643, 1361480099,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  1451860756, 0, 0, 0, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group57_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626083919, group57_pathWords0, 2, [1, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords0.checked 17901626083919 = true from checked_of_cells (cells := group57_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w9437, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, some w944, none,
  none, some w800, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, some w32145, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w25839, some w130, some w342, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, some w1570, some w349, some w15, some w18377, some w851, some w1273, some w124, some w142,
  none, none, none, some w1173, some w8476, none, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w4165, some w684, some w15493, none, none, none, none,
  none, some w1816, some w86, none, some w1288, some w919, none, none, none, none, none, none,
  some w232, some w3843, none, none, none, none, none, none, none, none, none, some w268,
  some w4817, some w29303, none, none, none, none, none, none, none, none, some w28764, some w3685,
  none, none, none, none, none, none, none, none, none, some w29304, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w7250,
  none, none, none, none, none, none, none, none, none, some w6044
]
private def group57_pathWords1 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 509115323410, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 662318425735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10344871233, 15729124673, 18631729953, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 15729054738, 18631729938, 23211909906, 28078986258, 32373953554,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 17488644515, 22567881123, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946928148, 40926261780, 45506441748, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41394901607, 43843135111, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901608, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1164483121, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164483122
]⟩

private def group57_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626084111, group57_pathWords1, 3, [0, 1, 3]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group57_pathWords1.checked 17901626084111 = true from checked_of_cells (cells := group57_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w1656, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, none,
  some w79, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9964,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w5774, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group57_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 509115323425, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114151473, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2019897636, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group57_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626084119, group57_pathWords2, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group57_pathWords2.checked 17901626084119 = true from checked_of_cells (cells := group57_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, none, some w2123,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, some w1693, none, none,
  none, none, none, some w2741, some w11290, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1109, none, some w1506, none, none, none, none,
  none, some w671, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  some w1640, none, none, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23661, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14846
]
private def group57_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 17740302755, 22583609763, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946712148, 0, 45507547940, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 1451860769, 0, 0,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1411811747,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844136005
]⟩

private def group57_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626084887, group57_pathWords3, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group57_pathWords3.checked 17901626084887 = true from checked_of_cells (cells := group57_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w422, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, some w1503, some w1067,
  none, none, none, none, some w1570, some w349, some w15, none, none, some w607, some w124, some w88,
  none, none, none, some w1173, some w8476, none, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w266, none, some w546, none, none, none, none,
  none, some w1816, some w86, some w3540, some w564, some w8636, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9107, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w11109
]
private def group57_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 32373957953, 36946732353,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 0, 0,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567881123, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946650708, 0, 45507555860, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 36946977093, 40926126405, 45506306373, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860756, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019762501
]⟩

private def group57_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626087951, group57_pathWords4, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group57_pathWords4.checked 17901626087951 = true from checked_of_cells (cells := group57_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w1656, none, none, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, none, some w342, some w2535, none, none, none,
  none, some w30005, none, none, none, some w349, some w2592, none, none, none, none, some w30004,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, none, none, none, none, some w2174, none, none, none, none,
  none, none, none, none, none, some w30002, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, some w6387,
  some w1640, none, none, none, none, some w3650, none, none, none, some w9973, some w4310, none,
  none, none, none, some w12733, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, none, none, none, some w10097,
  none, none, none, none, none, none, none, none, none, some w25725
]
private def group57_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 509115323425, 0, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 0, 18631729953, 22658261793, 0, 0, 0,
  0, 45506384673, 0, 0, 0, 18631729938, 22658261778, 0, 0,
  0, 0, 45506384658, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  0, 0, 0, 0, 45506441508, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45506371893, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 1183425313, 1451860769, 0, 0,
  0, 0, 2844152609, 0, 0, 0, 1183425298, 1451860754, 0,
  0, 0, 0, 2844152594, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 0, 0, 0, 2844152612, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844148277
]⟩

private def group57_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626090263, group57_pathWords5, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords5.checked 17901626090263 = true from checked_of_cells (cells := group57_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, none, none, none, none, none,
  some w26, some w2, some w136, none, some w793, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, none, some w342, some w2535, none, some w8520, none,
  none, none, none, none, none, some w349, some w2592, none, some w9273, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1687, none, some w1672, none, none, none, none, none, none, none,
  none, none, some w86, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w6387,
  some w1640, none, some w850, none, none, none, none, none, none, some w9973, some w4310, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9107, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w14593
]
private def group57_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 0, 18631729953, 22658261793, 0, 32373941825, 0,
  0, 0, 0, 0, 0, 18631729938, 22658261778, 0, 32373937250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772308,
  0, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1183425313, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 1183425298, 1451860754, 0,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860756, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019701061
]⟩

private def group57_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626092047, group57_pathWords6, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords6.checked 17901626092047 = true from checked_of_cells (cells := group57_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w5065, some w721, some w19808, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, none,
  none, some w19973, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, some w247, some w19972, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w448, some w5817, none,
  none, some w1334, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, some w1100, none, none, none, none, none, none,
  some w96, none, none, some w1875, none, none, none, none, none, none, none, none,
  none, some w30010, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, some w149, some w1499, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8398, some w1139, none, none, some w25730, none, none,
  none, none, none, none, some w4750, none, none, some w2206, none, none, none, none,
  none, none, none, none, none, some w12734
]
private def group57_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 490790754865, 591149754145, 662303049505,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105096005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103137575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27793175585, 31819707425, 0,
  0, 45506446113, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45506446119, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 1737073441, 2019902241,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935877, 2023371333, 0, 0, 2844160581, 0, 0,
  0, 0, 0, 0, 2023371862, 0, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844152871
]⟩

private def group57_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626147383, group57_pathWords7, 2, [0, 4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords7.checked 17901626147383 = true from checked_of_cells (cells := group57_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w5065, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, some w14, some w2493, some w27065, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12471,
  some w1640, some w149, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, some w4967, some w515, none, none, none,
  none, none, none, none, none, some w8397, some w2282, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group57_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 490790754865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 23211909921, 27153439281, 30692383281, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164472881, 1451860769, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 1754935588, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935589, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group57_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626147479, group57_pathWords8, 2, [0, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords8.checked 17901626147479 = true from checked_of_cells (cells := group57_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w100, some w1656, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, some w1575,
  some w18974, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, none, some w6446, some w277, some w7333, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1585, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, some w284, some w7402, some w19302, none, none, none, none, none, none,
  some w96, some w23, some w18969, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, some w19301, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8398, some w1139, none, none, none, none, none,
  none, none, none, none, some w11097
]
private def group57_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 444690813985, 509115323425, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 36946929441,
  41395062561, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 0, 22589901219, 27181681059,
  30674422179, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946929444, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650981, 41390602341, 45506568501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907014, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45506441511, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935877, 2023371333, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1913891206
]⟩

private def group57_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626147607, group57_pathWords9, 3, [4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords9.checked 17901626147607 = true from checked_of_cells (cells := group57_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w5065, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, some w3568, some w2570, none, none, none, none, none, some w4, some w198, some w5082,
  some w32085, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, some w247, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, some w489, some w342, some w14, none, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2741, some w11290, none, none, none, none, some w392, none, none,
  none, none, some w510, none, none, none, none, some w1506, none, none, none, none,
  none, none, none, none, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23474, some w12471,
  some w1640, none, none, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23534, some w23662, none, none, none,
  none, some w25729, none, none, none, none, some w2281, none, none, none, none, some w3383,
  none, none, none, none, none, none, none, none, none, some w14846
]
private def group57_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 490790754865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 662249637460, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 591146676805, 662253892165, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729054753, 18631729953, 23211909921, 0, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 17740302755, 22583609763, 0,
  0, 0, 0, 45506445843, 0, 0, 0, 0, 23229772068,
  0, 0, 0, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983066401, 1164472881, 1451860769, 0, 0,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164472851, 1411876371,
  0, 0, 0, 0, 2844160531, 0, 0, 0, 0,
  1451860772, 0, 0, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844136005
]⟩

private def group57_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626148375, group57_pathWords10, 2, [0, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords10.checked 17901626148375 = true from checked_of_cells (cells := group57_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w5065, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, none, none,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w1967, some w6446, some w277, some w7333, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, some w343, some w7416, none, none, none, none,
  none, some w671, some w21, some w284, some w7402, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w7797, some w3381, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w1307, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group57_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 490790754865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18625300899, 22589901219, 27181681059,
  30674422179, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 41390601812, 43774346836, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650981, 41390602341, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309170772, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group57_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626149399, group57_pathWords11, 3, [3, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group57_pathWords11.checked 17901626149399 = true from checked_of_cells (cells := group57_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, some w790, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, none, some w188,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w254, none, none, none,
  none, none, none, none, some w6446, some w277, some w7333, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w407, some w1403, some w165, none, none, none, none,
  none, some w671, some w21, some w1553, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12471,
  some w1640, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, none, none, none, some w9188,
  none, none, none, none, none, none, none, none, none, some w7834
]
private def group57_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 22589901219, 27181681059,
  30674422179, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946997829, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164472881, 1451860769, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 0, 0, 0, 2844143908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844144197
]⟩

private def group57_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626151447, group57_pathWords12, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group57_pathWords12.checked 17901626151447 = true from checked_of_cells (cells := group57_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w5065, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, some w1176,
  some w32058, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, none, some w484, some w407, some w343, none, none, none, none, none,
  none, none, some w21, some w2677, some w2545, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w348, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, some w24452, some w5223, none,
  none, none, none, none, none, none, some w1139, some w631, some w11164, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, some w3959, none, none, none, none, none, none, none,
  none, none, some w24783
]
private def group57_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 490790754865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 591146415685, 662249637445, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  0, 31819706660, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36946736709, 41390601797, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 2309171044, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2309165637, 2586998341, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 2586911847, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911848
]⟩

private def group57_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626155543, group57_pathWords13, 2, [3, 4, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords13.checked 17901626155543 = true from checked_of_cells (cells := group57_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30292, some w1370, none, some w1125, some w32104, some w11, none, none,
  none, some w2, none, none, some w30810, some w745, some w32089, none, none, none, none, none,
  some w30289, some w859, some w30803, none, none, some w0, none, none, none, none, some w7, none,
  some w19524, some w311, some w19796, none, none, none, none, none, none, some w4, some w198, none,
  none, some w32969, none, none, none, none, none, none, some w5, none, none, some w789,
  none, none, none, none, none, none, none, some w6, some w247, some w32965, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, none, none,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, some w1694, some w29171,
  none, none, none, some w26125, some w1741, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1820, some w928, some w30015, none, none, none, none,
  none, some w671, some w21, some w958, some w28538, some w30014, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w28531, some w30008, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410
]
private def group57_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565425, 434902833265, 0, 591147587185, 662268373105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 486314370370, 591146739010,
  662254937410, 0, 0, 0, 0, 0, 361338669475, 434900535715, 485940955555,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  485929616980, 591147398740, 662265366100, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105038405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41390925122, 43779646786, 0, 0, 0, 17741285795, 22583675299, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946671188, 41391584852, 45506564900, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946712421, 40910271045, 45506564677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366615, 45506445847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993
]⟩

private def group57_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626114583, group57_pathWords14, 3, [9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group57_pathWords14.checked 17901626114583 = true from checked_of_cells (cells := group57_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w4196, some w107, some w4037, some w11, none, none,
  some w26, some w2, some w285, none, some w15570, some w473, some w15694, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w13494, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, some w1102, some w3331, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, none, none, none, none, some w12918, none,
  some w418, some w41, none, none, none, none, none, none, some w12917, none, some w1091, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3675, some w13257, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w23326, none, none,
  none, none, some w850, none, some w193, some w6433, none, none, none, none, none, none,
  some w2427, none, some w398, some w25731, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17658, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 496765391890, 591152960530,
  662356513810, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728105165125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 0, 0, 0, 0, 31819706945, 0,
  41397146657, 45507564577, 0, 0, 0, 0, 0, 0, 31819706690,
  0, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40908366135, 45506445623, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650481, 0, 0, 0, 0, 1988731681,
  0, 2557891617, 2844160801, 0, 0, 0, 0, 0, 0,
  1988731666, 0, 2557891602, 2844160786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2556772663, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626212895, group57_pathWords15, 2, [0, 1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords15.checked 17901626212895 = true from checked_of_cells (cells := group57_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w4196, some w107, some w4037, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w448, some w5817, none,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w7335, some w246, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w5595, none, none, none, none,
  none, some w671, some w21, none, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2430, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 496765391905, 591152960545, 662356513825,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175585, 31819707425, 0,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31047836994,
  36947060034, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2556773153, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group57_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626212919, group57_pathWords16, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group57_pathWords16.checked 17901626212919 = true from checked_of_cells (cells := group57_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4196, some w107, some w4037, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w32971, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, some w22, some w484, none, none, some w5595, none, none, none, none,
  none, some w146, some w1945, none, none, some w30019, none, none, none, none, none, none,
  some w159, none, none, some w1003, none, none, none, none, none, none, none, none,
  none, some w30006, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17324, some w4967, some w515, none, none, some w642,
  none, none, none, none, none, some w8397, some w2282, none, none, some w3137, none, none,
  none, none, none, none, some w1865, none, none, some w2144, none, none, none, none,
  none, none, none, none, none, some w25728
]
private def group57_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 728105161300, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45506572580, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 45506572581, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45506437431, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451700516, 1754935588, 2023371044, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1754935589, 2023371045, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 0, 2844209750, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844152375
]⟩

private def group57_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626213015, group57_pathWords17, 2, [3, 4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords17.checked 17901626213015 = true from checked_of_cells (cells := group57_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, some w107, some w4037, some w32972, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, none,
  some w28540, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, some w246, some w6503, some w142,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 591152960545, 662356513825,
  728105178145, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 0,
  40910410785, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  36947060034, 41397282114, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891361, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group57_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626213143, group57_pathWords18, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group57_pathWords18.checked 17901626213143 = true from checked_of_cells (cells := group57_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w4441, none, none,
  some w26, some w2, some w698, none, some w15570, some w473, some w15694, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, some w944, some w3313,
  some w32182, some w13494, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, some w1102, some w15774, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, some w27087, some w1067,
  some w6146, none, none, none, some w1570, some w349, some w15, none, none, some w1273, some w1091, some w88,
  none, none, none, some w1173, some w8476, none, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w5020, some w28800, some w19303, none, none, none, none,
  none, some w1816, some w86, none, some w15291, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w15290, some w13257, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5780, some w11195, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 496765391890, 591152960530,
  662356513810, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 591152947525, 662356500805, 728105165125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728103129655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 31047836993, 36946732353,
  40922932545, 0, 0, 0, 15729054738, 18631729938, 23211909906, 0, 0,
  36946658658, 41397146642, 45507564562, 0, 0, 0, 17488644515, 22567881123, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36947059220, 41397281300, 45506572820, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 40910397765, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40908362295, 45506445623, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557681989, 2742427973, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626214927, group57_pathWords19, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group57_pathWords19.checked 17901626214927 = true from checked_of_cells (cells := group57_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w4196, some w107, some w4037, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, none, none,
  some w418, some w41, none, none, some w17, some w349, some w15, none, some w7335, some w246, some w6503, none,
  none, none, none, none, some w319, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, some w1239, some w5595, none, none, none, none,
  none, some w671, some w21, some w1447, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17324, none, some w515, none, none, some w642,
  none, none, none, none, none, none, some w1139, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25723
]
private def group57_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 0,
  41397146657, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31047836994,
  36947060034, 41397282114, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 40922850900, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36947059269, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451700516, 0, 2023371044, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844139831
]⟩

private def group57_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626214935, group57_pathWords20, 3, [3, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group57_pathWords20.checked 17901626214935 = true from checked_of_cells (cells := group57_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, some w4037, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, none, some w188,
  some w1483, some w41, none, none, some w17, some w349, some w15, none, some w254, some w246, some w6503, some w1695,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8427, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 662356513825,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  36947060034, 41397282114, 45507372354, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2556772919, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group57_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626216983, group57_pathWords21, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group57_pathWords21.checked 17901626216983 = true from checked_of_cells (cells := group57_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w4196, some w107, some w4037, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, none, some w18407, some w2814,
  some w418, some w41, none, none, some w17, some w349, some w2592, none, some w7335, some w246, some w6503, none,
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
private def group57_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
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
  41397146657, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 31047836994,
  36947060034, 41397282114, 0, 0, 0, 0, 0, 0, 0,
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

private def group57_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626221079, group57_pathWords22, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group57_pathWords22.checked 17901626221079 = true from checked_of_cells (cells := group57_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w4196, some w107, some w4037, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, none, none,
  some w418, some w41, none, none, some w17, some w349, some w15, none, some w7335, some w246, some w6503, none,
  none, none, none, none, some w6446, some w277, some w7333, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w407, some w343, some w5595, none, none, none, none,
  none, some w671, some w21, some w284, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14563, some w1139, none, none, some w1539, none, none,
  none, none, none, none, some w11097, none, none, some w2206, none, none, none, none,
  none, none, none, none, none, some w12734
]
private def group57_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 0,
  41397146657, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31047836994,
  36947060034, 41397282114, 0, 0, 0, 0, 0, 22589901219, 27181681059,
  30674422179, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946736724, 41390601812, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650981, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1752371781, 2023371333, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 1913891206, 0, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844152871
]⟩

private def group57_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626278423, group57_pathWords23, 3, [4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group57_pathWords23.checked 17901626278423 = true from checked_of_cells (cells := group57_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, some w30467, some w1606, some w30859, none, none, some w13, none, none,
  none, some w2130, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, some w3973, some w302, some w3977, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7250,
  some w1640, some w23925, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, some w4967, some w515, none, none, none,
  none, none, none, none, none, some w8398, some w1139, none, none, none, none, none,
  none, none, none, none, some w4750
]
private def group57_pathWords24 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 375417091105, 435815068705, 504266109985, 0, 0,
  728121033505, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 23463568161, 27238441761, 31516631841, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164483121, 1451860769, 1752515361, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 1754935588, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935877, 2023371333, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862
]⟩

private def group57_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626606135, group57_pathWords24, 2, [0, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords24.checked 17901626606135 = true from checked_of_cells (cells := group57_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, some w133, some w6980, some w30851, none, none, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, some w5080, some w32056, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, some w484, some w266, some w10289, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w348, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4967, some w515, some w7797, some w3381, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, some w1140, some w612, none, none, none, none, none,
  none, none, none, some w5216, some w3647, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group57_pathWords25 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 361422690865, 422072326705, 503625325105, 0, 0,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 591146411860, 662249572180, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 31819706660, 36946650708, 41390597972, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1754935588, 2023371044, 2309170772, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263, 2586911831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group57_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626608151, group57_pathWords25, 2, [3, 5, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords25.checked 17901626608151 = true from checked_of_cells (cells := group57_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w5606, some w59, some w4650, some w32171, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, some w4663, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, some w3320, some w4442,
  none, none, none, none, none, none, none, some w6, some w247, some w32963, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w302, some w3977, some w188,
  some w6948, some w4185, none, none, some w17, some w349, some w4143, some w303, some w5002, some w6934, some w28791, some w4627,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w6148, some w165, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w28525, some w30001, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24719, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords26 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 428045980705, 517983327265, 591151977505, 662339802145,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728100840535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 27238441761, 31516631841, 36946990113,
  41396163617, 45507502881, 0, 0, 15729124674, 18631729938, 23463568146, 27238441746, 31516631826,
  36946998594, 41396237634, 45507502866, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40906073175, 45506307159, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557829921, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group57_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626610199, group57_pathWords26, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group57_pathWords26.checked 17901626610199 = true from checked_of_cells (cells := group57_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, some w137, some w2033, some w30853, none, none, some w11, none, none,
  none, some w2130, some w136, some w2032, some w30852, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, none, none, none, none, none, none, some w4, some w198, some w2913,
  some w32047, none, none, none, none, none, none, none, some w5, some w185, some w3320, none,
  none, none, none, none, none, none, none, some w2457, some w247, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2535, some w302, some w3977, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w321, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, some w149, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8398, some w1139, none, none, none, none, none,
  none, none, none, none, some w4968
]
private def group57_pathWords27 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 362514326305, 430965367585, 503694598945, 0, 0,
  728121033265, 0, 0, 0, 298341475090, 362514326290, 430965367570, 503694598930, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 591146403445, 662249433205, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22658261793, 27238441761, 31516631841, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935877, 2023371333, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334
]⟩

private def group57_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626614295, group57_pathWords27, 2, [0, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords27.checked 17901626614295 = true from checked_of_cells (cells := group57_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, some w4187, some w182, some w5065, none, none, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, some w484, some w407, some w343, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w348, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4967, some w515, some w5494, some w5223, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11097, some w1140, some w612, none, none, none, none, none,
  none, none, none, some w5216, some w3647, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group57_pathWords28 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 361438419505, 434906896945, 490790754865, 0, 0,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 31819706660, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1754935588, 2023371044, 2309171028, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1913891206, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263, 2586911831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group57_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626671639, group57_pathWords28, 2, [3, 5, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords28.checked 17901626671639 = true from checked_of_cells (cells := group57_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w30777, some w4196, some w107, some w4037, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, some w32967, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, some w185, some w3320, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w302, some w3977, some w2212,
  some w418, some w30012, none, none, some w17, some w349, some w4143, some w303, some w5002, some w246, some w6503, some w30011,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w28535, some w5595, none, none, none, none,
  none, some w671, some w21, none, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24699, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords29 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 449263916065, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 728103334180, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 27238441761, 31516631841, 36947055649,
  41397146657, 45506458401, 0, 0, 15729124674, 18631729938, 23463568146, 27238441746, 31516631826,
  36947060034, 41397282114, 45506458386, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40908566820, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2556785441, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group57_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626737175, group57_pathWords29, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group57_pathWords29.checked 17901626737175 = true from checked_of_cells (cells := group57_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w143, none, some w443, some w11, none, none,
  some w26, some w2, some w285, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  some w4205, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, some w12918, none,
  some w79, some w41, none, none, some w1570, some w349, some w15, some w1035, some w12917, none, some w124, some w88,
  none, none, none, none, none, some w755, some w248, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w1672, none, some w584, some w326, none, none, none, none,
  none, some w1816, some w86, none, some w282, some w8597, none, none, none, none, none, none,
  some w232, some w90, some w7406, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 31819706945, 0,
  40926265905, 45507564577, 0, 0, 15729054738, 18631729938, 23211909906, 27793174850, 31819706690,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41390606181, 43776116581, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390712950, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630276127, group57_pathWords30, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group57_pathWords30.checked 17901630276127 = true from checked_of_cells (cells := group57_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w624, none, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  some w5086, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, some w2668, none, none,
  some w80, some w1334, none, none, some w1570, some w349, some w15, some w1845, some w27249, none, some w85, some w1358,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, some w584, some w326, none, none, none, none,
  none, some w1816, some w86, none, some w282, some w8609, none, none, none, none, none, none,
  some w232, some w90, some w11521, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6054, none, some w6860, some w4324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508216715650, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 27182929953, 0, 0,
  40926266145, 45506446113, 0, 0, 15729054738, 18631729938, 23211909906, 27793175570, 31819707410,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41390606181, 43823302501, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41393662070, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2019902226, 0, 2556773138, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630276143, group57_pathWords31, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 38
  validPaths := (show group57_pathWords31.checked 17901630276143 = true from checked_of_cells (cells := group57_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w448, some w5817, none,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w1619, none, some w85, some w1358,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175585, 31819707425, 0,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31763704194,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group57_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630276151, group57_pathWords32, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group57_pathWords32.checked 17901630276151 = true from checked_of_cells (cells := group57_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w8030, none, some w3006, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, none,
  some w8585, some w1204, none, none, some w1570, some w349, some w15, some w1224, some w6913, none, some w124, some w88,
  none, none, none, some w4985, none, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, some w28754, some w4822, none, none, none, none,
  none, some w400, some w15081, none, some w282, none, none, none, none, none, none, none,
  some w479, some w90, none, some w1055, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2427, none, some w398, some w4324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6071, some w9183, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17781
]
private def group57_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  509115310420, 0, 662272697620, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  41392039233, 43797407041, 0, 0, 15729054738, 18631729938, 23211909906, 27180378498, 31760558466,
  0, 40926265650, 45507564562, 0, 0, 0, 17538976163, 0, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 41392039188, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 31819706901, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1988731666, 0, 2557891602, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543, 2843874663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736871049
]⟩

private def group57_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630276175, group57_pathWords33, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group57_pathWords33.checked 17901630276175 = true from checked_of_cells (cells := group57_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w9437, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, some w32146, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w349, none, none, some w851, none, some w124, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1672, none, some w684, some w15493, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w1389, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6044, none, none,
  some w2427, none, some w1615, some w12733, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24117, none, some w24696, some w25169,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496, some w7297, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group57_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 509115323410, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662318426215, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18631729938, 0, 0, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31819706900, 0, 40926261780, 45506441748, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164483122, 0, 0,
  1988731666, 0, 2557891346, 2844152594, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2019897876, 0, 2556768788, 2740355604, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2843882855,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group57_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630276367, group57_pathWords34, 2, [1, 3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords34.checked 17901630276367 = true from checked_of_cells (cells := group57_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, none,
  some w8585, some w1204, none, none, some w1570, some w349, some w15, some w1224, none, none, some w124, some w88,
  none, none, none, some w2534, some w5242, some w755, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w1109, some w4816, some w11611, none, none, none, none,
  none, some w1816, some w86, none, some w28753, some w5290, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, some w1685, none, some w24821, none,
  none, none, none, none, none, none, some w14586, none, some w17712, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group57_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  41392039233, 43797407041, 0, 0, 15729054738, 18631729938, 23211909906, 27180378498, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946712148, 41392043540, 45502109268, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41392038213, 43797406021, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 2023371284, 0, 2587002388, 0, 0, 0, 0,
  0, 0, 0, 1988243781, 0, 2587002725, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group57_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630277135, group57_pathWords35, 3, [3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group57_pathWords35.checked 17901630277135 = true from checked_of_cells (cells := group57_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w143, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, none, some w2123,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, some w1693, none, none,
  none, none, none, some w2534, some w11290, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1109, some w5569, some w1506, none, none, none, none,
  none, some w671, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w6515, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, some w8428, none,
  none, none, none, none, none, none, some w17454, none, some w4317, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group57_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18623924643, 22583609763, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946712148, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 2557874980, 0, 0, 0, 0,
  0, 0, 0, 2019635781, 0, 2557874757, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group57_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630277143, group57_pathWords36, 3, [3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group57_pathWords36.checked 17901630277143 = true from checked_of_cells (cells := group57_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w6092, some w342, some w14, none, none, some w1067,
  some w8585, some w1204, none, none, some w1570, some w349, some w15, some w1224, none, some w1273, some w124, some w88,
  none, none, none, some w1173, some w8476, some w755, none, none, some w123, some w5872, none, none,
  none, none, some w1687, some w82, some w1672, some w266, some w584, some w1451, none, none, none, none,
  none, some w1816, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w5849, some w114,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7761, none, some w4310, none,
  none, none, none, some w4324, none, none, none, none, some w17292, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14847
]
private def group57_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15728796993, 18631729953, 23211909921, 0, 0, 36946732353,
  41392039233, 43797407041, 0, 0, 15729054738, 18631729938, 23211909906, 27180378498, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567881123, 27180304803,
  0, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946650708, 41392043604, 45507552020, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632066, 0, 1451860754, 0,
  0, 0, 0, 2844152850, 0, 0, 0, 0, 1410501027,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844139845
]⟩

private def group57_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630278159, group57_pathWords37, 3, [1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group57_pathWords37.checked 17901630278159 = true from checked_of_cells (cells := group57_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w422, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w342, some w14, none, some w1503, none,
  some w8585, some w5594, none, none, some w1570, some w349, some w15, some w1224, none, some w607, some w124, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, some w4375, some w546, none, none, none, none,
  none, some w1816, some w86, none, some w564, some w8636, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11109, none, some w24695, some w25192, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18631729953, 23211909921, 0, 32373957953, 0,
  41392039233, 45502129473, 0, 0, 15729054738, 18631729938, 23211909906, 27180378498, 0,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 40926126405, 45506306373, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019762501, 0, 2556633413, 2741510469, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630280207, group57_pathWords38, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group57_pathWords38.checked 17901630280207 = true from checked_of_cells (cells := group57_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w443, none, none, none,
  some w26, some w2, some w136, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  some w1101, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, none, some w342, some w2535, none, none, none,
  some w8585, none, none, none, none, some w349, some w2592, none, none, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1687, none, none, none, some w584, none, none, none, none, none,
  none, none, none, none, some w2547, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23324, none, some w6387,
  some w1640, none, none, none, some w24822, none, none, none, none, some w9973, some w4310, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w12629, none,
  none, none, none, none, none, none, none, none, some w24823
]
private def group57_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 0, 18631729953, 22658261793, 0, 0, 0,
  41392039233, 0, 0, 0, 0, 18631729938, 22658261778, 0, 0,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772308,
  0, 0, 0, 41392043604, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41392043589, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312513, 0, 1183425313, 1451860769, 0, 0,
  0, 2587002433, 0, 0, 0, 0, 1183425298, 1451860754, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2587002452, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587002437
]⟩

private def group57_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630284303, group57_pathWords39, 2, [0, 1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords39.checked 17901630284303 = true from checked_of_cells (cells := group57_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w19379, some w845, some w19527, none, some w527, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w19524, some w311, some w62, some w2134, none, none, none, none, none, some w31, some w944, none,
  some w32126, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, some w32125, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, none,
  some w8585, some w1204, none, none, some w1570, some w349, some w15, some w1224, none, none, some w124, some w88,
  none, none, none, none, some w2209, some w755, some w27050, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w1820, some w28755, some w3549, none, none, none, none,
  none, some w1816, some w86, some w958, some w4177, some w29255, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w29254, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8437, some w25126,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361169984050, 434890119730, 486495787570, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  485929616980, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662272635205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272627735, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  41392039233, 43797407041, 0, 0, 15729054738, 18631729938, 23211909906, 27180378498, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23204104611, 27180304803,
  30405986723, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946671188, 41392039700, 45502002772, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 36946712421, 41392042309, 43797344581, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43797337111, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587002644, 2737334036, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630308879, group57_pathWords40, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group57_pathWords40.checked 17901630308879 = true from checked_of_cells (cells := group57_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, none, none,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w1419, some w6446, some w277, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w407, some w343, some w326, none, none, none, none,
  none, some w671, some w21, some w284, some w282, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group57_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630216099, 22589901219, 27181681059,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650981, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group57_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630341655, group57_pathWords41, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group57_pathWords41.checked 17901630341655 = true from checked_of_cells (cells := group57_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, none, some w15570, some w473, some w15694, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, some w944, none,
  some w32176, some w13494, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, some w1102, some w15774, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1816, some w86, none, some w15291, some w739, none, none, none, none, none, none,
  some w232, none, some w761, some w4620, none, none, none, none, none, none, none, none,
  some w15290, some w13257, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23924, some w14586, none, some w5780, some w9163, none, none,
  none, none, none, none, some w5489, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, some w17658, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords42 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 0, 496765391890, 591152960530,
  662356513810, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662354534725, 728105165125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728103129655, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 40910397765, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 0, 40908362295, 45506445623, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1752375621, 1988243781, 0, 2557681989, 2742559045, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 2556772663, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630407183, group57_pathWords42, 2, [4, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords42.checked 17901630407183 = true from checked_of_cells (cells := group57_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4196, some w107, some w4037, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, none, none,
  some w418, some w41, none, none, some w17, some w349, some w15, none, some w7335, some w246, some w6503, none,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w1921, some w5595, none, none, none, none,
  none, some w671, some w21, none, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14484,
  none, none, none, none, some w193, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17661, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 0, 0,
  41397146657, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31047836994,
  36947060034, 41397282114, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40837019220, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164473121, 0, 0, 0,
  0, 2557891617, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2556899620, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group57_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630407191, group57_pathWords43, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group57_pathWords43.checked 17901630407191 = true from checked_of_cells (cells := group57_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w19386, some w84, some w19529, none, none, none, none, none,
  some w26, some w2, some w19385, some w83, some w19528, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, some w694,
  some w32098, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, none, none, some w202, some w2075, some w18411, none,
  none, none, none, none, none, none, some w203, some w692, some w18412, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w232, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7756, none, none,
  some w1640, some w149, some w850, none, none, none, none, none, none, none, some w4310, some w312,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23928, some w2204, none, none, none, none, none,
  none, none, none, none, some w23962
]
private def group57_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362765984545, 434991899425, 499668067105, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362765984530, 434991899410, 499668067090, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 591147386725, 662265165925, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 0, 0, 22675039009, 27186993713, 31229254193, 0,
  0, 0, 0, 0, 0, 0, 22675038994, 27186993714, 31229254194,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312769, 0, 0, 1451860769, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 1451860754, 1737073426,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935621, 2023371077, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1947445638
]⟩

private def group57_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626343951, group57_pathWords44, 2, [0, 1, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords44.checked 17901626343951 = true from checked_of_cells (cells := group57_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2131, none, none, none, none, some w443, none, none, none,
  some w26, some w2130, none, some w8018, some w624, none, some w32066, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w6979, some w782,
  some w6988, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8072, some w6230,
  none, none, none, none, none, none, none, some w39, some w1102, some w604, none, none,
  none, none, none, none, none, none, some w7008, none, none, none, none, none,
  none, none, none, none, none, some w7013, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w303, some w5002, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w232, none, some w2025, some w1055, none, none, none, none, none, none, none, none,
  some w13125, some w8630, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w2427, none, some w398, some w4324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, some w9151, some w12721, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298341475105, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298341475090, 0, 443792206210, 508216715650, 0,
  662251599490, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 375417090580, 435815068180,
  504266109460, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157510, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637869705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27238441746, 31516631826,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 41390606166, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 41390605911, 45502108759, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1988731666, 0, 2557891602, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973271, 2843874391,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901630800399, group57_pathWords45, 2, [1, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords45.checked 17901630800399 = true from checked_of_cells (cells := group57_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, none, none,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, some w11515, some w2026,
  none, none, none, none, none, some w2167, some w248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w2986, some w1009, none, none, none, none,
  none, some w671, some w21, none, some w1057, none, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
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
private def group57_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41390990658, 43780629826, 0, 0, 0, 0, 0, 27181287843,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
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

private def group57_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901632373271, group57_pathWords46, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group57_pathWords46.checked 17901632373271 = true from checked_of_cells (cells := group57_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, none, some w38, some w11, none, none,
  some w26, some w2, some w285, none, none, none, some w354, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1249, some w12918, none,
  some w2604, some w283, none, none, some w1570, some w349, some w15, some w1035, some w12917, none, some w10303, some w771,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, some w398, some w17810, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175105, 31819706945, 0,
  41398195233, 43896951841, 0, 0, 15729054738, 18631729938, 23211909906, 27793174850, 31819706690,
  0, 41398195218, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  0, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2743489554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634470431, group57_pathWords47, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group57_pathWords47.checked 17901634470431 = true from checked_of_cells (cells := group57_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, none,
  some w2604, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, some w267, some w142,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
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
private def group57_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 0,
  41398195233, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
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

private def group57_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634470679, group57_pathWords48, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group57_pathWords48.checked 17901634470679 = true from checked_of_cells (cells := group57_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w354, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, some w1067,
  some w2344, some w5875, none, none, some w1570, some w349, some w15, none, none, some w1273, some w10303, some w771,
  none, none, none, some w1173, some w8476, none, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w266, some w4818, some w1451, none, none, none, none,
  none, some w1816, some w86, none, some w28810, some w5042, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24049, none, some w4545, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9147, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 36946732353,
  41398265153, 45503112513, 0, 0, 15729054738, 18631729938, 23211909906, 0, 0,
  36946658658, 41398195218, 43896951826, 0, 0, 0, 17488644515, 22567881123, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946650708, 41398264340, 45507552020, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41398182213, 43896938821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1988305221, 0, 2557878597, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553365863, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634472463, group57_pathWords49, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group57_pathWords49.checked 17901634472463 = true from checked_of_cells (cells := group57_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w5065, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, some w814, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, none, none,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, none, none, some w267, none,
  none, none, none, none, some w6446, some w277, some w7333, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w407, some w1766, some w1951, none, none, none, none,
  none, some w671, some w21, some w284, some w28812, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w28811, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w24852, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w25210, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 490790754865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 0,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 22589901219, 27181681059,
  30674422179, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650981, 41398202949, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41398195239, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2587387684, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2743489575,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group57_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634535959, group57_pathWords50, 3, [3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group57_pathWords50.checked 17901634535959 = true from checked_of_cells (cells := group57_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4196, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, none, none,
  some w1482, some w283, none, none, some w17, some w349, some w15, none, some w7335, some w246, some w267, some w2221,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w5595, none, none, none, none,
  none, some w671, some w21, none, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14563, some w12541, none, none, some w1194, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group57_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 496765391905, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 0, 0,
  40860275745, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31047836994,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1752371781, 1988301381, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group57_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634601495, group57_pathWords51, 3, [4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group57_pathWords51.checked 17901634601495 = true from checked_of_cells (cells := group57_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, none, none, none, some w38, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, some w1474,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w302, some w3977, none,
  some w2604, some w283, none, none, some w17, some w349, some w4143, some w303, some w5002, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w5839, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, some w9145, some w5510, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords52 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 0, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 27238441761, 31516631841, 0,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23463568146, 27238441746, 31516631826,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40853718390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group57_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901634994711, group57_pathWords52, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group57_pathWords52.checked 17901634994711 = true from checked_of_cells (cells := group57_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w354, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, none,
  some w2344, some w1204, none, none, some w1570, some w349, some w15, some w1224, none, none, some w10303, some w771,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, some w584, some w326, none, none, none, none,
  none, some w1816, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w6831, none, some w295,
  none, none, none, none, some w24851, none, none, none, none, some w1498, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3133
]
private def group57_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  41398265153, 43797407041, 0, 0, 15729054738, 18631729938, 23211909906, 27180378498, 0,
  0, 41398195218, 43896951826, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 596075841, 0, 1164411681, 0, 0, 0,
  0, 2587387201, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391572
]⟩

private def group57_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901638664719, group57_pathWords53, 3, [0, 1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group57_pathWords53.checked 17901638664719 = true from checked_of_cells (cells := group57_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w3439, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, some w32049, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, some w22, some w484, none, some w28693, none, none, none, none, none,
  none, some w146, some w1945, none, some w1484, none, none, none, none, none, none, none,
  some w159, none, some w882, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, some w4967, some w515, none, some w24810, none,
  none, none, none, none, none, some w8397, some w2282, none, some w17707, none, none, none,
  none, none, none, none, some w1865, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group57_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249490535, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41390593668, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 41391785829, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 1754935588, 2023371044, 0, 2586990212, 0, 0, 0, 0,
  0, 0, 1754935589, 2023371045, 0, 2586986597, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group57_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642859159, group57_pathWords54, 2, [3, 4, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords54.checked 17901642859159 = true from checked_of_cells (cells := group57_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w132, none, some w2466, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w245, some w281, none,
  some w28773, some w141, none, none, some w17, some w349, some w15, some w258, some w708, none, some w6947, some w142,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3297, none, none, none, none, none, none, none, some w115,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24050, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11148, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group57_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27188110113, 32373953569, 0,
  41395061793, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 41395058754, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988383521,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554475879, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group57_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642859287, group57_pathWords55, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group57_pathWords55.checked 17901642859287 = true from checked_of_cells (cells := group57_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w698, none, some w131, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w2226, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2464, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w342, some w14, some w245, some w1344, some w1067,
  some w11519, some w10359, none, none, some w1570, some w349, some w15, some w258, some w708, some w1273, some w124, some w88,
  none, none, none, some w1173, some w12817, none, some w11350, none, some w123, some w3298, none, none,
  none, none, some w1687, some w82, some w1672, some w266, some w4609, some w1451, none, none, none, none,
  none, some w1816, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w1873, none, none, none, none, none, none, none, none, some w268,
  some w113, some w9405, none, none, none, none, none, none, none, none, some w3165, some w114,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14593
]
private def group57_pathWords56 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508224447250, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662249568325, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18631729953, 23211909921, 27188110113, 31764027953, 36946732353,
  41391913025, 45504356913, 0, 0, 15729054738, 18631729938, 23211909906, 27188110098, 31764027954,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 23120349603, 0,
  31710284195, 0, 40926265635, 45504356883, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946650708, 41390598020, 45507552020, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45504082535, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019701061
]⟩

private def group57_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642861071, group57_pathWords56, 3, [1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group57_pathWords56.checked 17901642861071 = true from checked_of_cells (cells := group57_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w489, some w342, some w14, some w245, some w8504, none,
  some w79, some w41, none, none, some w17, some w349, some w15, some w258, some w708, none, none, none,
  none, none, none, none, some w319, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, some w4609, none, none, none, none, none,
  none, some w671, some w21, none, some w28695, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w7970, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9964,
  some w1702, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group57_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15729054753, 18631729953, 23211909921, 27188110113, 31713696305, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 41390598020, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390598213, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774268551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114151473, 1418306337, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group57_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642861079, group57_pathWords57, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group57_pathWords57.checked 17901642861079 = true from checked_of_cells (cells := group57_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w11, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2440, some w245, some w2670, none,
  some w79, some w41, none, none, some w17, some w349, some w2536, some w258, some w2669, none, none, none,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, some w871, some w1484, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, none,
  some w1702, none, some w850, none, none, none, none, none, none, none, some w2065, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group57_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23161578273, 27188110113, 31751512865, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23161578258, 27188110098, 31751512850,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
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

private def group57_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642867223, group57_pathWords58, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group57_pathWords58.checked 17901642867223 = true from checked_of_cells (cells := group57_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, none,
  some w32057, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w245, some w1344, none,
  some w79, some w41, none, none, some w17, some w349, some w15, some w258, some w708, none, none, none,
  none, none, none, none, some w3057, some w277, some w7333, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w407, some w343, some w7416, none, none, none, none,
  none, some w671, some w21, some w284, some w28744, some w29131, none, none, none, none, none, none,
  some w96, some w23, some w5571, some w3547, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8398, some w1139, none, none, none, none, none,
  none, none, none, none, some w11097
]
private def group57_pathWords59 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249629765, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 0, 23205284259, 27181681059,
  30674422179, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946736724, 41390601812, 43774346836, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650981, 41391974469, 43774339141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935877, 2023371333, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1913891206
]⟩

private def group57_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642924567, group57_pathWords59, 3, [4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group57_pathWords59.checked 17901642924567 = true from checked_of_cells (cells := group57_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, none, some w132, some w107, some w4037, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, some w1344, none,
  some w2023, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w5026, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3675, some w5050, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23679, none, some w850, none, some w193, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8427, some w10094, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group57_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 0, 508224447265, 591152960545, 662356513825,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 31764027953, 0,
  40874963745, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418097441, 0, 1988731681,
  0, 2557891617, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2556772919, 2844008759,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group57_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901642990103, group57_pathWords60, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords60.checked 17901642990103 = true from checked_of_cells (cells := group57_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, none, none, some w131, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, some w245, some w1344, none,
  some w8585, some w1204, none, none, some w1570, some w349, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, some w584, some w326, none, none, none, none,
  none, some w1816, some w86, none, some w282, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group57_pathWords61 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 27188110113, 31764027953, 0,
  41392039233, 43797407041, 0, 0, 15729054738, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41390606181, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group57_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901647053327, group57_pathWords61, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group57_pathWords61.checked 17901647053327 = true from checked_of_cells (cells := group57_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w245, some w1344, none,
  some w2604, some w283, none, none, some w17, some w349, some w15, some w258, some w708, none, some w267, none,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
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
private def group57_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27188110113, 31764027953, 0,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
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

private def group57_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901651247639, group57_pathWords62, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group57_pathWords62.checked 17901651247639 = true from checked_of_cells (cells := group57_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group57_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w2907, none, none, some w11, none, none,
  some w26, some w2, some w285, none, some w2834, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w13425, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, none, some w342, some w14, none, some w275, none,
  none, none, none, none, none, some w349, some w15, none, some w289, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1687, none, some w1672, none, none, none, none, none, none, none,
  none, none, some w86, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  some w1640, none, some w850, none, none, none, none, none, none, some w2064, some w4310, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17336, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w2204
]
private def group57_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508292641345, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508292641090, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 0, 18631729953, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 0, 18631729938, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772308,
  0, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 1166648082, 1451860754, 0,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1486500372, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077
]⟩

private def group57_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901659636255, group57_pathWords63, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group57_pathWords63.checked 17901659636255 = true from checked_of_cells (cells := group57_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch9 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group57_seed0, group57_seed1, group57_seed2, group57_seed3, group57_seed4, group57_seed5, group57_seed6, group57_seed7, group57_seed8, group57_seed9, group57_seed10, group57_seed11, group57_seed12, group57_seed13, group57_seed14, group57_seed15, group57_seed16, group57_seed17, group57_seed18, group57_seed19, group57_seed20, group57_seed21, group57_seed22, group57_seed23, group57_seed24, group57_seed25, group57_seed26, group57_seed27, group57_seed28, group57_seed29, group57_seed30, group57_seed31, group57_seed32, group57_seed33, group57_seed34, group57_seed35, group57_seed36, group57_seed37, group57_seed38, group57_seed39, group57_seed40, group57_seed41, group57_seed42, group57_seed43, group57_seed44, group57_seed45, group57_seed46, group57_seed47, group57_seed48, group57_seed49, group57_seed50, group57_seed51, group57_seed52, group57_seed53, group57_seed54, group57_seed55, group57_seed56, group57_seed57, group57_seed58, group57_seed59, group57_seed60, group57_seed61, group57_seed62, group57_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
